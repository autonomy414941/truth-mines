/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.AxialODE
public import TruthMines.Core.LinearAlgebra.PlaneRotations.Plane
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axially invariant homogeneous harmonics in three dimensions

The genuine rotation action is the established coordinate plane rotation.
The meridional restriction of a nonzero axially invariant homogeneous
harmonic is a nonzero multiple of the ordinary Legendre polynomial of the
same degree. Its zeros on the open meridian are simple, with opposite signs
on either side of each zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Real Set Filter Metric Polynomial Finset
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Algebra.Polynomial.ShiftedLegendre

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.LinearAlgebra.PlaneRotations

/-- The native linear map realizing the ambient axial rotation. -/
abbrev axialRotationLinear (t : ℝ) : E 3 →L[ℝ] E 3 :=
  Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 3) (planeRotation (0:Fin 3) 1 (Real.cos t) (Real.sin t))

/-- The explicit angular calculation uses exactly the native Givens rotation. -/
theorem axialRotation_eq_linear (t : ℝ) (x : E 3) :
    axialRotation t x = axialRotationLinear t x := by
  ext i
  have h := congrFun (Matrix.ofLp_toEuclideanCLM
    (planeRotation (0:Fin 3) 1 (Real.cos t) (Real.sin t)) x) i
  change _ = (axialRotationLinear t x) i
  unfold axialRotationLinear
  rw [h]
  fin_cases i <;>
    simp [axialRotation,planeRotation,stdBasis,PiLp.smul_apply,PiLp.add_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]

/-- Actual SO(2) invariance of the centered germ is inherited by each
native homogeneous Taylor coefficient. -/
theorem homogeneousTaylorTerm_axial_invariant {U : Set (E 3)} (hU : IsOpen U)
    {u : E 3→ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E 3} (hp : p∈U) (k : ℕ)
    (hrot : ∀ t, (fun v => u (p+axialRotation t v)) =ᶠ[𝓝 0] fun v => u (p+v)) :
    ∀ t v, homogeneousTaylorTerm k u p (axialRotation t v) = homogeneousTaylorTerm k u p v := by
  obtain ⟨V,hV,hVe⟩ := smooth_local_extension hU hp hu
  let W (x : E 3) := V (p+x)
  have hW : ContDiff ℝ ∞ W := hV.comp (contDiff_const.add contDiff_id)
  have hT : Tendsto (fun x : E 3 => p+x) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun x : E 3 => p+x) := continuous_const.add continuous_id
    simpa using hc.continuousAt (x:=(0:E 3)).tendsto
  have hx : W =ᶠ[𝓝 0] fun x => u (p+x) := hVe.comp_tendsto hT
  intro t v
  let R := axialRotationLinear t
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa using R.continuous.continuousAt (x:=(0:E 3)).tendsto
  have hr := hrot t
  simp_rw [axialRotation_eq_linear] at hr
  have hWR : W ∘ R =ᶠ[𝓝 0] W :=
    (hx.comp_tendsto ht).trans (hr.trans hx.symm)
  have he := (hWR.iteratedFDeriv ℝ k).eq_of_nhds
  rw [R.iteratedFDeriv_comp_right hW 0 (i:=k) (by simp),map_zero] at he
  have hv := congrArg (fun A : (E 3) [×k]→L[ℝ] ℝ => A (fun _ => v)) he
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hv
  have hc : iteratedFDeriv ℝ k W 0=iteratedFDeriv ℝ k u p := by
    unfold W
    rw [iteratedFDeriv_comp_add_left,add_zero,(hVe.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [hc] at hv
  unfold homogeneousTaylorTerm
  rw [axialRotation_eq_linear]
  exact congrArg (fun z : ℝ => (k.factorial:ℝ)⁻¹*z) hv

private theorem axial_polar (x : E 3) :
    ∃ r φ θ : ℝ, θ∈Icc (0:ℝ) Real.pi ∧ x=r • axialRotation φ (axialMeridian θ) := by
  let z : ℂ := ⟨x 0,x 1⟩
  let w : ℂ := ⟨x 2,‖z‖⟩
  have ha : ‖w‖*Real.cos w.arg=x 2 := Complex.norm_mul_cos_arg w
  have hb : ‖w‖*Real.sin w.arg=‖z‖ := Complex.norm_mul_sin_arg w
  have hc : ‖z‖*Real.cos z.arg=x 0 := Complex.norm_mul_cos_arg z
  have hd : ‖z‖*Real.sin z.arg=x 1 := Complex.norm_mul_sin_arg z
  refine ⟨‖w‖,z.arg,w.arg,⟨Complex.arg_nonneg_iff.mpr (norm_nonneg z),Complex.arg_le_pi w⟩,?_⟩
  ext i
  fin_cases i <;> simp [axialRotation,axialMeridian,stdBasis,PiLp.smul_apply,PiLp.add_apply]
  · linear_combination -Real.cos z.arg*hb - hc
  · linear_combination -Real.sin z.arg*hb - hd
  · rfl

/-- A nonzero axially invariant homogeneous harmonic has a nonzero Legendre profile on the closed meridian. -/
theorem axial_harmonic_profile {P : E 3→ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hh : ∀ r x, P (r • x)=r^k*P x) (hLap : Laplacian.laplacian P=0)
    (hrot : ∀ φ x, P (axialRotation φ x)=P x) (hne : P≠0) :
    ∃ C : ℝ, C≠0 ∧ ∀ t∈Icc (0:ℝ) Real.pi,
      P (axialMeridian t)=C*axialLegendreProfile k t := by
  have hc : ContDiff ℝ ∞ axialMeridian :=
    (Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  obtain ⟨C,hC⟩ := smooth_meridional_legendre (hP.comp hc) k
    (fun t ht => axial_harmonic_angular_equation hP k hh hLap hrot ht)
  refine ⟨C,?_,hC⟩
  intro hz
  apply hne
  funext x
  obtain ⟨r,φ,θ,hθ,hx⟩ := axial_polar x
  have he := hC θ hθ
  change P (axialMeridian θ)=_ at he
  rw [hx,hh,hrot,he,hz]
  simp

private theorem shifted_real_ne (k : ℕ) : shiftedLegendreReal k ≠ 0 := by
  intro h
  have he := shiftedLegendre_eval_zero k
  rw [h,eval_zero] at he
  norm_num at he

private theorem legendre_root_deriv_ne (k : ℕ) {s : Finset ℝ}
    (hs : (shiftedLegendreReal k).roots=s.val) {x : ℝ} (hx : x∈s) :
    (shiftedLegendreReal k).derivative.eval x ≠ 0 := by
  have hroot : (shiftedLegendreReal k).IsRoot x := by
    apply (Polynomial.mem_roots (shifted_real_ne k)).mp
    rw [hs]
    exact hx
  have hm : (shiftedLegendreReal k).rootMultiplicity x=1 := by
    rw [← Polynomial.count_roots,hs]
    exact Multiset.count_eq_one_of_mem s.nodup hx
  intro h
  have he := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (shifted_real_ne k)).mpr
    ⟨hroot,h⟩
  omega

private def rootAngle (x : ℝ) := Real.arccos (1-2*x)

private theorem rootAngle_inside {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    rootAngle x∈Ioo (0:ℝ) Real.pi := by
  exact ⟨Real.arccos_pos.mpr (by linarith [hx.1]),
    Real.arccos_lt_pi.mpr (by linarith [hx.2])⟩

private theorem rootAngle_cos {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    Real.cos (rootAngle x)=1-2*x :=
  Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1])

/-- Exactly k distinct, simple zeros of the normalized profile on the open meridian. -/
theorem axialLegendreProfile_simple_zeros (k : ℕ) :
    ∃ T : Finset ℝ, T.card=k ∧
      (∀ t∈T, t∈Ioo (0:ℝ) Real.pi ∧ axialLegendreProfile k t=0 ∧
        deriv (axialLegendreProfile k) t≠0) ∧
      ∀ t∈Ioo (0:ℝ) Real.pi, axialLegendreProfile k t=0 ↔ t∈T := by
  obtain ⟨s,hs,hinside,hroots⟩ := shiftedLegendre_simple_roots k
  let T := s.image rootAngle
  have hcard : T.card=k := by
    rw [Finset.card_image_of_injOn,hs]
    intro x hx y hy he
    have h := congrArg Real.cos he
    rw [rootAngle_cos (hinside x hx),rootAngle_cos (hinside y hy)] at h
    linarith
  refine ⟨T,hcard,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    have hti := rootAngle_inside (hinside x hx)
    have he : (1-Real.cos (rootAngle x))/2=x := by rw [rootAngle_cos (hinside x hx)]; ring
    refine ⟨hti,?_,?_⟩
    · unfold axialLegendreProfile
      rw [he]
      apply (Polynomial.mem_roots (shifted_real_ne k)).mp
      rw [hroots]
      exact hx
    · rw [(axialLegendreProfile_hasDerivAt k _).deriv,he]
      exact mul_ne_zero (legendre_root_deriv_ne k hroots hx)
        (div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hti.1 hti.2).ne' (by norm_num))
  · intro t ht
    constructor
    · intro hz
      let x := (1-Real.cos t)/2
      have hx : x∈s := by
        have h : x∈(shiftedLegendreReal k).roots := (Polynomial.mem_roots (shifted_real_ne k)).mpr hz
        rwa [hroots] at h
      refine Finset.mem_image.mpr ⟨x,hx,?_⟩
      unfold rootAngle x
      have he : 1-2*((1-Real.cos t)/2)=Real.cos t := by ring
      rw [he,Real.arccos_cos ht.1.le ht.2.le]
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      unfold axialLegendreProfile
      have he : (1-Real.cos (rootAngle x))/2=x := by rw [rootAngle_cos (hinside x hx)]; ring
      rw [he]
      apply (Polynomial.mem_roots (shifted_real_ne k)).mp
      rw [hroots]
      exact hx

private theorem simple_zero_crossing {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : f t=0) (hD : deriv f t≠0) :
    ∃ δ>0, ∀ e∈Ioo (0:ℝ) δ, f (t-e)*f (t+e)<0 := by
  have hcd := (contDiff_infty_iff_deriv.mp hf).2
  have hnear : {z | |deriv f z-deriv f t| < |deriv f t|/2}∈𝓝 t := by
    apply ((isOpen_lt ((hcd.continuous.sub continuous_const).abs) continuous_const).mem_nhds)
    simp [abs_pos.mpr hD]
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,fun e he => ?_⟩
  have htl : t-e<t := by linarith [he.1]
  have htr : t<t+e := by linarith [he.1]
  obtain ⟨l,hl,hleft⟩ := exists_deriv_eq_slope f htl hf.continuous.continuousOn
    ((hf.differentiable (by simp)).differentiableOn)
  obtain ⟨r,hr,hright⟩ := exists_deriv_eq_slope f htr hf.continuous.continuousOn
    ((hf.differentiable (by simp)).differentiableOn)
  have hlb : l∈ball t δ := by
    rw [mem_ball,Real.dist_eq,abs_of_neg (by linarith [hl.2])]
    linarith [hl.1,he.2]
  have hrb : r∈ball t δ := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (by linarith [hr.1])]
    linarith [hr.2,he.2]
  have hL0 : |deriv f l-deriv f t| < |deriv f t|/2 := hb hlb
  have hR0 : |deriv f r-deriv f t| < |deriv f t|/2 := hb hrb
  have hL := abs_lt.mp hL0
  have hR := abs_lt.mp hR0
  rw [ht] at hleft hright
  have hl' : deriv f l * e = - f (t-e) := by
    have h := (eq_div_iff (show t-(t-e)≠0 by linarith [he.1])).mp hleft
    linarith
  have hr' : deriv f r * e = f (t+e) := by
    have h := (eq_div_iff (show t+e-t≠0 by linarith [he.1])).mp hright
    linarith
  rcases lt_or_gt_of_ne hD with hd|hd
  · rw [abs_of_neg hd] at hL hR
    have hlneg : deriv f l<0 := by linarith [hL.2]
    have hrneg : deriv f r<0 := by linarith [hR.2]
    have hlpos : 0<f (t-e) := by nlinarith [mul_neg_of_neg_of_pos hlneg he.1]
    have hrneg' : f (t+e)<0 := by nlinarith [mul_neg_of_neg_of_pos hrneg he.1]
    exact mul_neg_of_pos_of_neg hlpos hrneg'
  · rw [abs_of_pos hd] at hL hR
    have hlpos : 0<deriv f l := by linarith [hL.1]
    have hrpos : 0<deriv f r := by linarith [hR.1]
    have hlneg : f (t-e)<0 := by nlinarith [mul_pos hlpos he.1]
    have hrpos' : 0<f (t+e) := by nlinarith [mul_pos hrpos he.1]
    exact mul_neg_of_neg_of_pos hlneg hrpos'

/-- On the open meridian, exactly k simple zeros, with a strict
sign change at each of them. -/
theorem axial_harmonic_nodal_rays {P : E 3→ℝ} (hP : ContDiff ℝ ∞ P)
    (k : ℕ) (hh : ∀ r x, P (r • x)=r^k*P x) (hLap : Laplacian.laplacian P=0)
    (hrot : ∀ φ x, P (axialRotation φ x)=P x) (hne : P≠0) :
    ∃ T : Finset ℝ, T.card=k ∧
      (∀ t∈T, t∈Ioo (0:ℝ) Real.pi ∧ P (axialMeridian t)=0 ∧
        deriv (P ∘ axialMeridian) t≠0 ∧ ∃ δ>0, ∀ e∈Ioo (0:ℝ) δ,
          P (axialMeridian (t-e))*P (axialMeridian (t+e))<0) ∧
      ∀ t∈Ioo (0:ℝ) Real.pi, P (axialMeridian t)=0 ↔ t∈T := by
  obtain ⟨C,hC,h⟩ := axial_harmonic_profile hP k hh hLap hrot hne
  obtain ⟨T,hTc,hT,hT'⟩ := axialLegendreProfile_simple_zeros k
  have hsm : ContDiff ℝ ∞ (P ∘ axialMeridian) := hP.comp
    ((Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const))
  refine ⟨T,hTc,?_,?_⟩
  · intro t ht
    obtain ⟨hti,hz,hd⟩ := hT t ht
    have hEq : (P ∘ axialMeridian) =ᶠ[𝓝 t] (fun x => C*axialLegendreProfile k x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hti] with x hx
      exact h x ⟨hx.1.le,hx.2.le⟩
    have hdz : deriv (P ∘ axialMeridian) t≠0 := by
      rw [hEq.deriv_eq]
      rw [((axialLegendreProfile_hasDerivAt k t).const_mul C).deriv]
      have hd' := hd
      rw [(axialLegendreProfile_hasDerivAt k t).deriv] at hd'
      exact mul_ne_zero hC hd'
    have hzero : P (axialMeridian t)=0 := by rw [h t ⟨hti.1.le,hti.2.le⟩,hz,mul_zero]
    exact ⟨hti,hzero,hdz,simple_zero_crossing hsm hzero hdz⟩
  · intro t ht
    rw [h t ⟨ht.1.le,ht.2.le⟩,mul_eq_zero,or_iff_right hC]
    exact hT' t ht

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
