/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.LeadingTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The angular equation of a homogeneous Euclidean harmonic function

The identities are computed using the actual second Fréchet derivative,
not a formal spherical-coordinate Laplace operator. On a great circle
the normalized angular equation in dimension two is the oscillator.
For axial invariance in dimension three one obtains the meridional
Legendre equation.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
variable {n : ℕ}

/-- The unit plane direction at angle t. -/
def planarRay (t : ℝ) : E 2 :=
  Real.cos t • stdBasis 0 + Real.sin t • stdBasis 1

/-- Tangent to the unit plane circle. -/
def planarTangent (t : ℝ) : E 2 :=
  -Real.sin t • stdBasis 0 + Real.cos t • stdBasis 1

/-- Unit meridional direction, measured from the third coordinate axis. -/
def axialMeridian (t : ℝ) : E 3 :=
  Real.sin t • stdBasis 0 + Real.cos t • stdBasis 2

/-- Unit tangent to the meridian. -/
def axialTangent (t : ℝ) : E 3 :=
  Real.cos t • stdBasis 0 + -Real.sin t • stdBasis 2

/-- The actual action of a plane rotation on the first two coordinates,
fixing the third. -/
def axialRotation (t : ℝ) (x : E 3) : E 3 :=
  (Real.cos t*x 0 - Real.sin t*x 1) • stdBasis 0 +
  (Real.sin t*x 0 + Real.cos t*x 1) • stdBasis 1 + x 2 • stdBasis 2

theorem planarRay_hasDerivAt (t : ℝ) :
    HasDerivAt planarRay (planarTangent t) t := by
  exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

private theorem planarTangent_hasDerivAt (t : ℝ) :
    HasDerivAt planarTangent (-planarRay t) t := by
  have h := (((Real.hasDerivAt_sin t).neg).smul_const (stdBasis (0:Fin 2))).add
    ((Real.hasDerivAt_cos t).smul_const (stdBasis (1:Fin 2)))
  convert h using 1
  · funext s; simp [planarTangent,neg_smul]
  · simp [planarRay,neg_smul,add_comm]

theorem axialMeridian_hasDerivAt (t : ℝ) :
    HasDerivAt axialMeridian (axialTangent t) t := by
  exact ((Real.hasDerivAt_sin t).smul_const _).add ((Real.hasDerivAt_cos t).smul_const _)

private theorem axialTangent_hasDerivAt (t : ℝ) :
    HasDerivAt axialTangent (-axialMeridian t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (stdBasis (0:Fin 3))).add
    (((Real.hasDerivAt_sin t).neg).smul_const (stdBasis (2:Fin 3)))
  convert h using 1
  · funext s; simp [axialTangent,neg_smul]
  · simp [axialMeridian,neg_smul,add_comm]

private abbrev Hess (P : E n → ℝ) (x v w : E n) :=
  bilinearIteratedFDerivTwo ℝ P x v w

private theorem Hess_eq (P : E n → ℝ) (x v w : E n) :
    Hess P x v w = fderiv ℝ (fderiv ℝ P) x v w := rfl

private theorem laplacian_trace (P : E n → ℝ) (x : E n) :
    Laplacian.laplacian P x = ∑ i : Fin n, Hess P x (stdBasis i) (stdBasis i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis P
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  exact (by simpa [stdBasis,EuclideanSpace.basisFun_apply] using
    (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜:=ℝ) P x (stdBasis i) (stdBasis i)).symm)

private theorem curve_first {P : E n → ℝ} (hP : ContDiff ℝ ∞ P)
    {c dc : ℝ → E n} (hc : ∀ t, HasDerivAt c (dc t) t) (t : ℝ) :
    HasDerivAt (fun s => P (c s)) (fderiv ℝ P (c t) (dc t)) t :=
  ((hP.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t (hc t)

private theorem curve_second {P : E n → ℝ} (hP : ContDiff ℝ ∞ P)
    {c dc ddc : ℝ → E n} (hc : ∀ t, HasDerivAt c (dc t) t)
    (hdc : ∀ t, HasDerivAt dc (ddc t) t) (t : ℝ) :
    HasDerivAt (deriv (fun s => P (c s)))
      (Hess P (c t) (dc t) (dc t) + fderiv ℝ P (c t) (ddc t)) t := by
  have he : deriv (fun s => P (c s)) = fun s => fderiv ℝ P (c s) (dc s) := by
    funext s
    exact (curve_first hP hc s).deriv
  rw [he,Hess_eq]
  have hs := hP.fderiv_right (m:=∞) (by simp)
  have h := ((hs.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t (hc t)
  exact h.clm_apply (hdc t)

private theorem euler_first {P : E n → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ)
    (hh : ∀ t x, P (t • x)=t^k*P x) (x : E n) :
    fderiv ℝ P x x = (k:ℝ)*P x := by
  have h := curve_first hP (c:=fun t => t • x) (dc:=fun _ => x)
    (fun t => by simpa using (hasDerivAt_id t).smul_const x) 1
  have he : (fun t : ℝ => P (t • x)) = fun t => t^k*P x := funext fun t => hh t x
  rw [he,one_smul] at h
  have h' := ((hasDerivAt_pow k (1:ℝ)).mul_const (P x))
  simp only [one_pow,mul_one] at h'
  exact h.unique h'

private theorem euler_second {P : E n → ℝ} (hP : ContDiff ℝ ∞ P) (k : ℕ)
    (hh : ∀ t x, P (t • x)=t^k*P x) (x : E n) :
    Hess P x x x = (k:ℝ)*((k:ℝ)-1)*P x := by
  have hcd := hP.fderiv_right (m:=∞) (by simp)
  have h := ((hcd.differentiable (by simp) x).hasFDerivAt).clm_apply (hasFDerivAt_id x)
  have he : (fun y => fderiv ℝ P y y) = fun y => (k:ℝ)*P y :=
    funext (euler_first hP k hh)
  simp only [id_eq] at h
  rw [he] at h
  have h' := ((hP.differentiable (by simp) x).hasFDerivAt).const_mul (k:ℝ)
  have hc := congrArg (fun L : E n →L[ℝ] ℝ => L x) (h.unique h')
  simp [Hess_eq, euler_first hP k hh,smul_eq_mul,ContinuousLinearMap.flip_apply] at hc ⊢
  linarith

private theorem planar_trace (P : E 2 → ℝ) (x : E 2) (t : ℝ) :
    Hess P x (planarRay t) (planarRay t) +
      Hess P x (planarTangent t) (planarTangent t) =
        Laplacian.laplacian P x := by
  rw [laplacian_trace,Fin.sum_univ_two]
  unfold planarRay planarTangent
  simp only [Hess,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination
    (bilinearIteratedFDerivTwo ℝ P x (stdBasis 0) (stdBasis 0) + bilinearIteratedFDerivTwo ℝ P x (stdBasis 1) (stdBasis 1)) *
      (Real.sin_sq_add_cos_sq t)

private theorem axial_trace (P : E 3 → ℝ) (x : E 3) (t : ℝ) :
    Hess P x (axialMeridian t) (axialMeridian t) +
      Hess P x (axialTangent t) (axialTangent t) +
        Hess P x (stdBasis 1) (stdBasis 1) = Laplacian.laplacian P x := by
  rw [laplacian_trace,Fin.sum_univ_three]
  unfold axialMeridian axialTangent
  simp only [Hess,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination
    (bilinearIteratedFDerivTwo ℝ P x (stdBasis 0) (stdBasis 0) + bilinearIteratedFDerivTwo ℝ P x (stdBasis 2) (stdBasis 2)) *
      (Real.sin_sq_add_cos_sq t)

/-- The angular profile of an actual homogeneous harmonic function in the
plane solves the constant-coefficient oscillator equation. -/
theorem planar_harmonic_angular_equation {P : E 2 → ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hh : ∀ r x, P (r • x)=r^k*P x) (hLap : Laplacian.laplacian P=0)
    (t : ℝ) :
    HasDerivAt (deriv (P ∘ planarRay))
      (-((k:ℝ)^2)*P (planarRay t)) t := by
  have h := curve_second hP planarRay_hasDerivAt planarTangent_hasDerivAt t
  have ht := planar_trace P (planarRay t) t
  rw [hLap] at ht
  change _ + _ = 0 at ht
  have he := euler_second hP k hh (planarRay t)
  have hval : Hess P (planarRay t) (planarTangent t) (planarTangent t) +
      fderiv ℝ P (planarRay t) (-planarRay t) = -((k:ℝ)^2)*P (planarRay t) := by
    rw [map_neg,euler_first hP k hh]
    linarith
  rw [hval] at h
  exact h

private def orbitMeridian (θ φ : ℝ) : E 3 :=
  (Real.sin θ * Real.cos φ) • stdBasis 0 +
    (Real.sin θ * Real.sin φ) • stdBasis 1 + Real.cos θ • stdBasis 2

private def orbitMeridianD (θ φ : ℝ) : E 3 :=
  (- (Real.sin θ * Real.sin φ)) • stdBasis 0 +
    (Real.sin θ * Real.cos φ) • stdBasis 1

private def orbitMeridianDD (θ φ : ℝ) : E 3 :=
  (- (Real.sin θ * Real.cos φ)) • stdBasis 0 +
    (- (Real.sin θ * Real.sin φ)) • stdBasis 1

private theorem orbitMeridian_eq (θ φ : ℝ) :
    orbitMeridian θ φ = axialRotation φ (axialMeridian θ) := by
  simp [orbitMeridian,axialRotation,axialMeridian,stdBasis,PiLp.smul_apply,PiLp.add_apply,
    mul_comm]

private theorem orbitMeridian_hasDerivAt (θ φ : ℝ) :
    HasDerivAt (orbitMeridian θ) (orbitMeridianD θ φ) φ := by
  have h := (((Real.hasDerivAt_cos φ).const_mul (Real.sin θ)).smul_const (stdBasis (0:Fin 3))).add
      (((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).smul_const (stdBasis (1:Fin 3)))
  convert h.add_const (Real.cos θ • stdBasis 2) using 1
  · rfl
  · simp [orbitMeridianD,mul_neg]

private theorem orbitMeridianD_hasDerivAt (θ φ : ℝ) :
    HasDerivAt (orbitMeridianD θ) (orbitMeridianDD θ φ) φ := by
  have h := ((((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).neg).smul_const (stdBasis (0:Fin 3))).add
      (((Real.hasDerivAt_cos φ).const_mul (Real.sin θ)).smul_const (stdBasis (1:Fin 3)))
  convert h using 1
  · funext s; simp [orbitMeridianD,neg_smul]
  · simp [orbitMeridianDD,mul_neg]

private theorem axial_azimuthal_hess {P : E 3 → ℝ} (hP : ContDiff ℝ ∞ P)
    (hrot : ∀ φ x, P (axialRotation φ x)=P x) (θ : ℝ) :
    (Real.sin θ)^2*Hess P (axialMeridian θ) (stdBasis 1) (stdBasis 1) =
      Real.sin θ * fderiv ℝ P (axialMeridian θ) (stdBasis 0) := by
  have h := curve_second hP (orbitMeridian_hasDerivAt θ) (orbitMeridianD_hasDerivAt θ) 0
  have he : (fun s => P (orbitMeridian θ s)) = fun _ => P (axialMeridian θ) := by
    funext s
    rw [orbitMeridian_eq,hrot]
  rw [he] at h
  have hz : deriv (fun _ : ℝ => P (axialMeridian θ)) = 0 := by ext; simp
  rw [hz] at h
  have hzero := h.deriv
  have hm : orbitMeridian θ 0 = axialMeridian θ := by
    simp [orbitMeridian,axialMeridian]
  have hm' : orbitMeridianD θ 0 = Real.sin θ • stdBasis 1 := by simp [orbitMeridianD]
  have hm'' : orbitMeridianDD θ 0 = -(Real.sin θ) • stdBasis 0 := by simp [orbitMeridianDD]
  rw [hm,hm',hm''] at hzero
  simp only [deriv_zero,Pi.zero_apply,Hess,map_smul,LinearMap.smul_apply,smul_eq_mul] at hzero
  change _ = _ at hzero
  unfold Hess
  linear_combination -hzero


/-- The meridional equation in dimension three, in nonsingular weighted
form valid on the entire meridian. -/
theorem axial_harmonic_angular_equation {P : E 3 → ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hh : ∀ r x, P (r • x)=r^k*P x) (hLap : Laplacian.laplacian P=0)
    (hrot : ∀ φ x, P (axialRotation φ x)=P x) {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    Real.sin t * deriv (deriv (P ∘ axialMeridian)) t +
      Real.cos t * deriv (P ∘ axialMeridian) t +
        (k:ℝ)*((k:ℝ)+1)*Real.sin t*P (axialMeridian t) = 0 := by
  have h1 := (curve_first hP axialMeridian_hasDerivAt t).deriv
  have h2 := (curve_second hP axialMeridian_hasDerivAt axialTangent_hasDerivAt t).deriv
  change deriv (P ∘ axialMeridian) t = _ at h1
  change deriv (deriv (P ∘ axialMeridian)) t = _ at h2
  have htrace := axial_trace P (axialMeridian t) t
  rw [hLap] at htrace
  change _ + _ + _ = 0 at htrace
  have heuler := euler_first hP k hh (axialMeridian t)
  have hrad := euler_second hP k hh (axialMeridian t)
  have haz := axial_azimuthal_hess hP hrot t
  have hsin : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have he : Real.sin t • axialMeridian t + Real.cos t • axialTangent t =
      stdBasis (0:Fin 3) := by
    ext i
    fin_cases i <;> simp [axialMeridian,axialTangent,stdBasis,PiLp.add_apply,PiLp.smul_apply] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  have he' := congrArg (fderiv ℝ P (axialMeridian t)) he
  simp only [map_add,map_smul,smul_eq_mul] at he'
  rw [h1,h2,map_neg,heuler]
  rw [← he',heuler] at haz
  have haz' : Real.sin t * Hess P (axialMeridian t) (stdBasis 1) (stdBasis 1) =
      Real.sin t*((k:ℝ)*P (axialMeridian t)) +
        Real.cos t*fderiv ℝ P (axialMeridian t) (axialTangent t) := by
    apply mul_left_cancel₀ hsin.ne'
    linear_combination haz
  linear_combination Real.sin t*htrace - Real.sin t*hrad - haz'

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
