/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitLayerCake
import Mathlib.Tactic

/-! # Actual angular product measures and orbit-averaged kernels

A radial block uses the canonical pushed-forward sphere measure,
multiplied by its source Jacobian. The signed one-dimensional block
uses a single point mass. A product of these measures is the angular
measure in the genuine Euclidean polar-coordinate decomposition.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- A sphere of radius r, with its actual surface Jacobian. -/
def radialOrbit (k:ℕ)(r:ℝ):Measure (Euclidean (k+2)):=
  ENNReal.ofReal (r^(k+1)) • (surfaceMeasure (k+2)).map
    (fun w:UnitSphere (k+2)=>r•(w:Euclidean (k+2)))

/-- The radial orbit with one inverse source-radius factor. -/
def radialInverseOrbit (k:ℕ)(r:ℝ):Measure (Euclidean (k+2)):=
  ENNReal.ofReal (r^k) • (surfaceMeasure (k+2)).map
    (fun w:UnitSphere (k+2)=>r•(w:Euclidean (k+2)))

instance radialOrbit_finite (k:ℕ)(r:ℝ):IsFiniteMeasure (radialOrbit k r):=by
  unfold radialOrbit
  have :IsFiniteMeasure ((surfaceMeasure (k+2)).map
    (fun w:UnitSphere (k+2)=>r•(w:Euclidean (k+2)))):=Measure.isFiniteMeasure_map _ _
  exact ⟨by rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

instance radialInverseOrbit_finite (k:ℕ)(r:ℝ):IsFiniteMeasure (radialInverseOrbit k r):=by
  unfold radialInverseOrbit
  have :IsFiniteMeasure ((surfaceMeasure (k+2)).map
    (fun w:UnitSphere (k+2)=>r•(w:Euclidean (k+2)))):=Measure.isFiniteMeasure_map _ _
  exact ⟨by rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Cap growth uniformly over the true radial orbit. -/
theorem radialOrbit_growth (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀(a:Euclidean (k+2)) (r s:ℝ),0<r→0<s→
      radialOrbit k r {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^(k+1)):=by
  obtain ⟨C,hC,h⟩:=radial_orbit_cap_bound k
  refine ⟨C,hC,?_⟩
  intro a r s hr hs
  unfold radialOrbit
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)]
  exact h a r s hr hs

theorem radialInverseOrbit_growth (k:ℕ):
    ∃C:ℝ,0<C ∧ ∀(a:Euclidean (k+2)) (r s:ℝ),0<r→0<s→
      radialInverseOrbit k r {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^k):=by
  obtain ⟨C,hC,h⟩:=radial_orbit_inverse_cap_bound k
  refine ⟨C,hC,?_⟩
  intro a r s hr hs
  unfold radialInverseOrbit
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)]
  exact h a r s hr hs

/-- Exact inverse radius weighting on a positive radius. -/
theorem radialInverseOrbit_eq (k:ℕ){r:ℝ}(hr:0<r):
    radialInverseOrbit k r=ENNReal.ofReal (r⁻¹) • radialOrbit k r:=by
  unfold radialInverseOrbit radialOrbit
  rw [smul_smul,←ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  congr 2
  rw [pow_succ]
  field_simp

/-- The signed one-dimensional coordinate has cap exponent zero. -/
theorem signedOrbit_growth (a r s:ℝ)(_hs:0<s):
    (Measure.dirac r) {x|‖a-x‖<s}≤ENNReal.ofReal (1*s^0):=by
  simp only [pow_zero,mul_one,ENNReal.ofReal_one]
  exact (measure_mono (subset_univ _)).trans_eq (by simp)

/-- Euclidean product distance, with the l² rather than the max norm.
It is exactly the distance of the two Euclidean coordinate blocks. -/
def orbitProductDistance {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    (a:A)(b:B)(z:A×B):ℝ:=Real.sqrt (‖a-z.1‖^2+‖b-z.2‖^2)

theorem orbitProductDistance_continuous {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    (a:A)(b:B):Continuous (orbitProductDistance a b):=by
  unfold orbitProductDistance
  fun_prop

theorem orbitProductDistance_fst_le {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    (a:A)(b:B)(z:A×B):‖a-z.1‖≤orbitProductDistance a b z:=by
  unfold orbitProductDistance
  calc
    _=Real.sqrt (‖a-z.1‖^2):=(Real.sqrt_sq (norm_nonneg _)).symm
    _≤_:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖b-z.2‖])

theorem orbitProductDistance_snd_le {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    (a:A)(b:B)(z:A×B):‖b-z.2‖≤orbitProductDistance a b z:=by
  unfold orbitProductDistance
  calc
    _=Real.sqrt (‖b-z.2‖^2):=(Real.sqrt_sq (norm_nonneg _)).symm
    _≤_:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖a-z.1‖])

/-- The intrinsic cap powers add for the two independent angular blocks.
Either block may be a true radial sphere or the signed singleton. -/
theorem product_orbit_growth {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (a:A)(b:B) (m n:ℕ) {C D:ℝ}(hC:0≤C)(_hD:0≤D)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n)):
    ∀s>0,(μ.prod ν) {z|orbitProductDistance a b z<s}≤
      ENNReal.ofReal ((C*D)*s^(m+n)):=by
  intro s hs
  have hsub:{z|orbitProductDistance a b z<s}⊆
      {x|‖a-x‖<s}×ˢ{x|‖b-x‖<s}:=by
    intro z hz
    exact ⟨(orbitProductDistance_fst_le a b z).trans_lt hz,
      (orbitProductDistance_snd_le a b z).trans_lt hz⟩
  calc
    _≤(μ.prod ν) ({x|‖a-x‖<s}×ˢ{x|‖b-x‖<s}):=measure_mono hsub
    _=μ {x|‖a-x‖<s}*ν {x|‖b-x‖<s}:=Measure.prod_prod _ _
    _≤ENNReal.ofReal (C*s^m)*ENNReal.ofReal (D*s^n):=by
      exact mul_le_mul' (hμ s hs) (hν s hs)
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity),pow_add];congr 1;ring

/-- True angular product potential, in the critical case. The input
lower distance may be chosen as the meridional distance or a larger
cutoff on a restricted orbit. -/
theorem product_orbit_critical_kernel {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (a:A)(b:B) (m n:ℕ) {C D d s:ℝ}(hC:0≤C)(hD:0≤D)
    (hd:0<d)(hds:d≤s)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (hsep:∀ᵐ z ∂μ.prod ν,d≤orbitProductDistance a b z):
    (∫⁻ z in {z|orbitProductDistance a b z<s},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n))⁻¹) ∂μ.prod ν)≤
      ENNReal.ofReal ((C*D)*(1+((m+n:ℕ):ℝ)*Real.log (s/d))):=by
  let P:=orbitProductDistance a b
  let Q:=fun z=>max d (P z)
  have hPm:Measurable P:=(orbitProductDistance_continuous a b).measurable
  have hQm:Measurable Q:=measurable_const.max hPm
  have hEQ:Q=ᵐ[μ.prod ν] P:=by filter_upwards [hsep] with z hz;exact max_eq_right hz
  have hg(t:ℝ)(ht:0<t):(μ.prod ν) {z|Q z<t}≤ENNReal.ofReal ((C*D)*t^(m+n)):=by
    apply (measure_mono (show {z|Q z<t}⊆{z|P z<t} by
      intro z hz;exact (le_max_right d (P z)).trans_lt hz)).trans
    exact product_orbit_growth μ ν a b m n hC hD hμ hν t ht
  have H:=inverse_kernel_critical_bound (μ.prod ν) Q hQm hd hds (mul_nonneg hC hD)
    (m+n) (fun _=>le_max_left _ _) hg
  have E:{z|Q z<s}=ᵐ[μ.prod ν]{z|P z<s}:=by
    filter_upwards [hEQ] with z hz; simp [hz]
  have EqM:(μ.prod ν).restrict {z|Q z<s}=(μ.prod ν).restrict {z|P z<s}:=
    Measure.restrict_congr_set E
  rw [EqM] at H
  exact (le_of_eq (lintegral_congr_ae (ae_mono (Measure.restrict_le_self) (hEQ.symm.fun_comp
    (fun t=>ENNReal.ofReal ((t^(m+n))⁻¹)))))).trans H

/-- True product angular potential with one or two extra powers,
or any positive integer excess. -/
theorem product_orbit_power_kernel {A B:Type*}[NormedAddCommGroup A][NormedAddCommGroup B]
    [MeasurableSpace A][BorelSpace A][MeasurableSpace B][BorelSpace B]
    [SecondCountableTopology A][SecondCountableTopology B]
    (μ:Measure A)(ν:Measure B)[SFinite μ][SFinite ν]
    (a:A)(b:B) (m n k:ℕ)(hk:0<k) {C D d s:ℝ}(hC:0≤C)(hD:0≤D)
    (hd:0<d)(hds:d≤s)
    (hμ:∀s>0,μ {x|‖a-x‖<s}≤ENNReal.ofReal (C*s^m))
    (hν:∀s>0,ν {x|‖b-x‖<s}≤ENNReal.ofReal (D*s^n))
    (hsep:∀ᵐ z ∂μ.prod ν,d≤orbitProductDistance a b z):
    (∫⁻ z in {z|orbitProductDistance a b z<s},
      ENNReal.ofReal ((orbitProductDistance a b z^(m+n+k))⁻¹) ∂μ.prod ν)≤
      ENNReal.ofReal ((C*D)*(1+((m+n+k:ℕ):ℝ)/k)*(d^k)⁻¹):=by
  let P:=orbitProductDistance a b
  let Q:=fun z=>max d (P z)
  have hPm:Measurable P:=(orbitProductDistance_continuous a b).measurable
  have hQm:Measurable Q:=measurable_const.max hPm
  have hEQ:Q=ᵐ[μ.prod ν] P:=by filter_upwards [hsep] with z hz;exact max_eq_right hz
  have hg(t:ℝ)(ht:0<t):(μ.prod ν) {z|Q z<t}≤ENNReal.ofReal ((C*D)*t^(m+n)):=by
    apply (measure_mono (show {z|Q z<t}⊆{z|P z<t} by
      intro z hz;exact (le_max_right d (P z)).trans_lt hz)).trans
    exact product_orbit_growth μ ν a b m n hC hD hμ hν t ht
  have H:=inverse_kernel_positive_power_bound (μ.prod ν) Q hQm hd hds (mul_nonneg hC hD)
    (m+n) k hk (fun _=>le_max_left _ _) hg
  have E:{z|Q z<s}=ᵐ[μ.prod ν]{z|P z<s}:=by
    filter_upwards [hEQ] with z hz;simp [hz]
  have EqM:(μ.prod ν).restrict {z|Q z<s}=(μ.prod ν).restrict {z|P z<s}:=
    Measure.restrict_congr_set E
  rw [EqM] at H
  exact (le_of_eq (lintegral_congr_ae (ae_mono (Measure.restrict_le_self) (hEQ.symm.fun_comp
    (fun t=>ENNReal.ofReal ((t^(m+n+k))⁻¹)))))).trans H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
