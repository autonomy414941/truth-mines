/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
public import TruthMines.Core.Probability.VonMisesFisher.Latitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Surface cap bounds for Euclidean radial-orbit potentials

The unit-sphere cap measure is the canonical Haar-derived surface
measure, not an assigned radial density. Scaling and a chord cap bound
control the source Jacobian of a radial block, uniformly in the center
and source radius (the first step of the orbit-averaging lemma).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Probability.VonMisesFisher

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem sphere_norm {d:ℕ}(w:UnitSphere d):‖(w:Euclidean d)‖=1:=by
  simpa only [mem_sphere,dist_zero_right] using w.property

private theorem small_cap_fraction_bound (k:ℕ){e:ℝ}(he:0<e)(he1:e<1):
    sphericalCapFrac (k+2) (1-e^2/2) ≤
      ((Real.pi/2)^(k+1)/wallisIntegral k)*e^(k+1):=by
  let c:=1-e^2/2
  let t:=Real.arccos c
  have hc₀:-1<c:=by dsimp[c];nlinarith [sq_nonneg e]
  have hc₁:c≤1:=by dsimp[c];nlinarith
  have ht:0≤t:=Real.arccos_nonneg _
  have htπ:t≤Real.pi:=Real.arccos_le_pi _
  have hct:Real.cos t=c:=Real.cos_arccos hc₀.le hc₁
  have H:=Real.cos_le_one_sub_mul_cos_sq (x:=t) (by rwa [abs_of_nonneg ht])
  rw [hct] at H
  have hp:0<Real.pi:=Real.pi_pos
  have ht2:t^2≤(Real.pi/2*e)^2:=by
    dsimp[c] at H
    have h2:0<Real.pi^2:=by positivity
    have h3: (1-e^2/2)*Real.pi^2≤(1-2/Real.pi^2*t^2)*Real.pi^2:=
      mul_le_mul_of_nonneg_right H h2.le
    field_simp [hp.ne'] at h3
    nlinarith only [h3]
  have hte:t≤Real.pi/2*e:=by
    exact (sq_le_sq₀ ht (by positivity)).mp ht2
  have hs:∀x∈Icc 0 t,Real.sin x ^ k ≤ t^k:=by
    intro x hx
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans htπ))
      ((Real.sin_le hx.1).trans hx.2) _
  have hi:=intervalIntegral.integral_mono_on (μ:=volume) ht
    ((Real.continuous_sin.pow k).intervalIntegrable 0 t)
    (intervalIntegrable_const (c:=t^k)) hs
  rw [intervalIntegral.integral_const] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  have hi':(∫ x in 0..t,Real.sin x ^ k)≤t^(k+1):=by
    rw [pow_succ]
    exact hi.trans_eq (mul_comm _ _)
  unfold sphericalCapFrac
  rw [show k+2-2=k by omega]
  change (∫ x in 0..t,Real.sin x^k)/wallisIntegral k≤_
  calc
    _≤t^(k+1)/wallisIntegral k:=
      div_le_div_of_nonneg_right hi' (wallisIntegral_pos k).le
    _≤(Real.pi/2*e)^(k+1)/wallisIntegral k:=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hte _) (wallisIntegral_pos k).le
    _=_:=by rw [mul_pow];ring

/-- Chord caps on the actual normalized sphere, with a bound in the
intrinsic dimension of the sphere. -/
theorem uniformSphere_chord_cap_bound (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀(a:UnitSphere (k+2)) (e:ℝ),0<e→
      (uniformSphere (Euclidean (k+2))) {w|‖(w:Euclidean (k+2))-(a:Euclidean (k+2))‖<e}≤
        ENNReal.ofReal (C*e^(k+1)):=by
  let C:=max 1 ((Real.pi/2)^(k+1)/wallisIntegral k)
  have hC:1≤C:=le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro a e he
  let μ:=uniformSphere (Euclidean (k+2))
  let north:UnitSphere (k+2):=⟨basisFirst (k+1),by
    rw [mem_sphere,dist_zero_right];exact norm_basisFirst _⟩
  obtain ⟨U,hU⟩:=exists_linearIsometryEquiv_unit_to_unit (sphere_norm a) (sphere_norm north)
  let A:Set (UnitSphere (k+2)):={w|‖(w:Euclidean (k+2))-(a:Euclidean (k+2))‖<e}
  change μ A≤_
  by_cases hlarge:1≤e
  · calc
      μ A≤μ univ:=measure_mono (subset_univ _)
      _=1:=measure_univ
      _≤ENNReal.ofReal (C*e^(k+1)):=by
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have H:1≤e^(k+1):=one_le_pow₀ hlarge
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr H)]
  · have he1:e<1:=lt_of_not_ge hlarge
    let c:=1-e^2/2
    have hc₀:-1<c:=by dsimp[c];nlinarith [sq_nonneg e]
    have hc₁:c≤1:=by dsimp[c];nlinarith
    let B:Set (UnitSphere (k+2)):={w|c≤(w:Euclidean (k+2)) 0}
    have hBm:MeasurableSet B:=measurableSet_le measurable_const
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
    have hAB:A⊆sphereMap U ⁻¹' B:=by
      intro w hw
      have H:‖U (w:Euclidean (k+2))-(north:Euclidean (k+2))‖<e:=by
        rw [←hU,←map_sub,U.norm_map]
        exact hw
      have eq:‖U (w:Euclidean (k+2))-(north:Euclidean (k+2))‖^2=2*(1-U (w:Euclidean (k+2)) 0):=by
        rw [norm_sub_sq_real,U.norm_map,sphere_norm w,sphere_norm north,real_inner_comm]
        rw [show (north:Euclidean (k+2))=basisFirst (k+1) from rfl,inner_basisFirst]
        ring
      have hsq:‖U (w:Euclidean (k+2))-(north:Euclidean (k+2))‖^2≤e^2:=
        pow_le_pow_left₀ (norm_nonneg _) H.le _
      rw [eq] at hsq
      change 1-e^2/2≤U (w:Euclidean (k+2)) 0
      linarith
    calc
      μ A≤μ (sphereMap U ⁻¹' B):=measure_mono hAB
      _=μ B:=by
        rw [←Measure.map_apply (continuous_sphereMap U).measurable hBm]
        exact congrArg (fun m:Measure (UnitSphere (k+2))=>m B) (map_uniformSphere U)
      _=ENNReal.ofReal (sphericalCapFrac (k+2) c):=uniformSphere_cap k hc₀ hc₁
      _≤ENNReal.ofReal (C*e^(k+1)):=ENNReal.ofReal_le_ofReal
        ((small_cap_fraction_bound k he he1).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

private theorem surfaceMeasure_eq_mass_mul_uniform (d:ℕ)(hd:0<d):
    surfaceMeasure d=ENNReal.ofReal (euclideanSurfaceMass d) • uniformSphere (Euclidean d):=by
  let :Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let :Nontrivial (Euclidean d):=inferInstance
  have hne:(surfaceMeasure d) univ≠0:=fun h=>
    (volume:Measure (Euclidean d)).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  unfold euclideanSurfaceMass uniformSphere
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),smul_smul,
    ENNReal.mul_inv_cancel hne (measure_ne_top _ _),one_smul]

/-- Actual scaled surface measure of an arbitrary Euclidean ball's
intersection with a radial orbit. The measure retains the source
Jacobian of dimension d-1. -/
theorem radial_orbit_cap_bound (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀(a:Euclidean (k+2)) (r s:ℝ),0<r→0<s→
      ENNReal.ofReal (r^(k+1))*(surfaceMeasure (k+2))
        {w|‖a-r•(w:Euclidean (k+2))‖<s} ≤
        ENNReal.ofReal (C*s^(k+1)):=by
  obtain ⟨D,hD,hcap⟩:=uniformSphere_chord_cap_bound k
  let C:=euclideanSurfaceMass (k+2)*D*2^(k+1)
  have hm:=euclideanSurfaceMass_pos (n:=k+2) (by omega)
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro a r s hr hs
  let A:Set (UnitSphere (k+2)):={w|‖a-r•(w:Euclidean (k+2))‖<s}
  change ENNReal.ofReal (r^(k+1))*surfaceMeasure (k+2) A≤_
  by_cases hA:A.Nonempty
  · obtain ⟨w₀,hw₀⟩:=hA
    have hsub:A⊆{w|‖(w:Euclidean (k+2))-(w₀:Euclidean (k+2))‖<2*s/r}:=by
      intro w hw
      change ‖a-r•(w:Euclidean (k+2))‖<s at hw
      change ‖a-r•(w₀:Euclidean (k+2))‖<s at hw₀
      have H:‖r•((w:Euclidean (k+2))-(w₀:Euclidean (k+2)))‖<2*s:=by
        rw [smul_sub,show r•(w:Euclidean (k+2))-r•(w₀:Euclidean (k+2))=
          (r•(w:Euclidean (k+2))-a)+(a-r•(w₀:Euclidean (k+2))) by abel]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_sub_rev (r•(w:Euclidean (k+2))) a]
        linarith
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
      exact (lt_div_iff₀ hr).2 (by simpa [mul_comm] using H)
    rw [surfaceMeasure_eq_mass_mul_uniform _ (by omega),Measure.smul_apply,smul_eq_mul]
    calc
      _≤ENNReal.ofReal (r^(k+1))*(ENNReal.ofReal (euclideanSurfaceMass (k+2))*
        ENNReal.ofReal (D*(2*s/r)^(k+1))):=
        by gcongr; exact (measure_mono hsub).trans (hcap _ _ (by positivity))
      _=ENNReal.ofReal (C*s^(k+1)):=by
        rw [←ENNReal.ofReal_mul hm.le,←ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        congr 1
        dsimp[C]
        rw [div_pow,mul_pow]
        field_simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hA,measure_empty,mul_zero]
    exact bot_le

/-- One inverse source-radius factor costs exactly one cap-power.
The bound holds even when the source orbit is smaller than the ball. -/
theorem radial_orbit_inverse_cap_bound (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀(a:Euclidean (k+2)) (r s:ℝ),0<r→0<s→
      ENNReal.ofReal (r^k)*(surfaceMeasure (k+2))
        {w|‖a-r•(w:Euclidean (k+2))‖<s} ≤
        ENNReal.ofReal (C*s^k):=by
  obtain ⟨D,hD,hcap⟩:=radial_orbit_cap_bound k
  let M:=euclideanSurfaceMass (k+2)
  have hm:0<M:=euclideanSurfaceMass_pos (n:=k+2) (by omega)
  let C:=max D M
  refine ⟨C,hD.trans_le (le_max_left _ _),?_⟩
  intro a r s hr hs
  let A:Set (UnitSphere (k+2)):={w|‖a-r•(w:Euclidean (k+2))‖<s}
  let ν:=surfaceMeasure (k+2)
  change ENNReal.ofReal (r^k)*ν A≤ENNReal.ofReal (C*s^k)
  rw [←ENNReal.ofReal_toReal (measure_ne_top ν A),←ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases H:s≤r
  · have hb:=hcap a r s hr hs
    change ENNReal.ofReal (r^(k+1))*ν A≤_ at hb
    rw [←ENNReal.ofReal_toReal (measure_ne_top ν A),←ENNReal.ofReal_mul (pow_nonneg hr.le _)] at hb
    have hb' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤D*s^(k+1))).1 hb
    have hnn:0≤D*s^k:=by positivity
    have h1:D*s^(k+1)≤D*s^k*r:=by
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_left H hnn
    have h2:r^k*(ν A).toReal≤D*s^k:=by
      apply (mul_le_mul_iff_right₀ hr).1
      convert hb'.trans h1 using 1 <;> (try rw [pow_succ]) <;> ring
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs.le _))
  · have hA:(ν A).toReal≤M:=
      ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _))
    have hpow:r^k≤s^k:=pow_le_pow_left₀ hr.le (le_of_not_ge H) _
    calc
      _≤r^k*M:=mul_le_mul_of_nonneg_left hA (by positivity)
      _≤s^k*M:=mul_le_mul_of_nonneg_right hpow hm.le
      _≤C*s^k:=by rw [mul_comm];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
