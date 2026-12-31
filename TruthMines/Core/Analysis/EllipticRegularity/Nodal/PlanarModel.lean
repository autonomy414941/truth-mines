/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.AngularCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Planar homogeneous harmonics and alternating angular rays

Every degree-k homogeneous harmonic in the plane restricts to a linear
combination of sine and cosine of k times the angle. For positive k,
a nonzero harmonic has 2k equally spaced rays with alternating signs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

private theorem oscillator_profile {f : ℝ→ℝ} (hf : Differentiable ℝ f)
    {k : ℝ} (hk : k≠0)
    (hODE : ∀ t, HasDerivAt (deriv f) (-(k^2)*f t) t) :
    ∃ A B : ℝ, ∀ t, f t = A*Real.cos (k*t) + B*Real.sin (k*t) := by
  let a (t : ℝ) := f t * Real.cos (k*t) - (deriv f t/k) * Real.sin (k*t)
  let b (t : ℝ) := f t * Real.sin (k*t) + (deriv f t/k) * Real.cos (k*t)
  have hc (t : ℝ) : HasDerivAt (fun s => Real.cos (k*s)) (-Real.sin (k*t)*k) t :=
    (Real.hasDerivAt_cos (k*t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
  have hs (t : ℝ) : HasDerivAt (fun s => Real.sin (k*s)) (Real.cos (k*t)*k) t :=
    (Real.hasDerivAt_sin (k*t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
  have ha (t : ℝ) : HasDerivAt a 0 t := by
    have h := (((hf t).hasDerivAt.mul (hc t))).sub (((hODE t).div_const k).mul (hs t))
    convert h using 1
    field_simp [hk]
    ring
  have hb (t : ℝ) : HasDerivAt b 0 t := by
    have h := (((hf t).hasDerivAt.mul (hs t))).add (((hODE t).div_const k).mul (hc t))
    convert h using 1
    field_simp [hk]
    ring
  have ha0 (t : ℝ) : a t = a 0 :=
    is_const_of_deriv_eq_zero (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) t 0
  have hb0 (t : ℝ) : b t = b 0 :=
    is_const_of_deriv_eq_zero (fun s => (hb s).differentiableAt) (fun s => (hb s).deriv) t 0
  refine ⟨a 0,b 0,fun t => ?_⟩
  rw [← ha0 t,← hb0 t]
  unfold a b
  linear_combination -f t * (Real.sin_sq_add_cos_sq (k*t))

private theorem planar_polar (x : E 2) :
    ∃ r : ℝ, ∃ t : ℝ, x = r • planarRay t := by
  let z : ℂ := ⟨x 0,x 1⟩
  refine ⟨‖z‖,z.arg,?_⟩
  ext i
  fin_cases i
  · simp [planarRay,stdBasis,PiLp.smul_apply,PiLp.add_apply,z]
  · simp [planarRay,stdBasis,PiLp.smul_apply,PiLp.add_apply,z]

/-- The planar restriction of a nonzero homogeneous harmonic function of
positive degree has the exact nonzero sine/cosine form. -/
theorem planar_harmonic_profile {P : E 2 → ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hk : 0<k) (hh : ∀ r x, P (r • x)=r^k*P x)
    (hLap : Laplacian.laplacian P=0) (hne : P≠0) :
    ∃ A B : ℝ, (A≠0 ∨ B≠0) ∧
      ∀ t : ℝ, P (planarRay t)=A*Real.cos ((k:ℝ)*t)+B*Real.sin ((k:ℝ)*t) := by
  have hdiff : Differentiable ℝ (P ∘ planarRay) :=
    (hP.differentiable (by simp)).comp (fun t => (planarRay_hasDerivAt t).differentiableAt)
  obtain ⟨A,B,h⟩ := oscillator_profile hdiff (Nat.cast_ne_zero.mpr hk.ne')
    (planar_harmonic_angular_equation hP k hh hLap)
  refine ⟨A,B,?_,h⟩
  by_contra! hz
  apply hne
  funext x
  obtain ⟨r,t,ht⟩ := planar_polar x
  have ht' := h t
  change P (planarRay t) = _ at ht'
  rw [ht,hh,ht',hz.1,hz.2]
  simp

/-- An exact alternating sequence of rays, with angle spacing pi/k.
For k at least two the first four rays have strictly alternating signs
within a single turn. -/
theorem planar_harmonic_alternating_rays {P : E 2 → ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hk : 0<k) (hh : ∀ r x, P (r • x)=r^k*P x)
    (hLap : Laplacian.laplacian P=0) (hne : P≠0) :
    ∃ θ C : ℝ, 0<C ∧ ∀ j : ℕ,
      P (planarRay (θ+(j:ℝ)*Real.pi/(k:ℝ))) = (-1:ℝ)^j*C := by
  obtain ⟨A,B,hn,h⟩ := planar_harmonic_profile hP k hk hh hLap hne
  let z : ℂ := ⟨A,B⟩
  have hz : z≠0 := by
    intro e
    rcases hn with hn|hn
    · exact hn (by simpa [z] using congrArg Complex.re e)
    · exact hn (by simpa [z] using congrArg Complex.im e)
  have hk' : (k:ℝ)≠0 := by positivity
  refine ⟨z.arg/(k:ℝ),‖z‖,norm_pos_iff.mpr hz,fun j => ?_⟩
  rw [h]
  have he : (k:ℝ)*(z.arg/(k:ℝ)+(j:ℝ)*Real.pi/(k:ℝ)) =
      z.arg + (j:ℝ)*Real.pi := by field_simp [hk']
  rw [he,Real.cos_add,Real.sin_add,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
  simp only [mul_zero,sub_zero,add_zero]
  have ha : ‖z‖*Real.cos z.arg=A := Complex.norm_mul_cos_arg z
  have hb : ‖z‖*Real.sin z.arg=B := Complex.norm_mul_sin_arg z
  rw [← ha,← hb]
  linear_combination ‖z‖*((-1:ℝ)^j)*(Real.sin_sq_add_cos_sq z.arg)

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
