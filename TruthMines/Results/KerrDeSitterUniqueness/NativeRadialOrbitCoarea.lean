/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOrbitAveragedKernels
import Mathlib.Tactic

/-! # Genuine polar coarea for the radial-orbit kernels

Lebesgue integration on one or two Euclidean radial blocks is exactly
integration over their radius coordinates and the source-Jacobian
weighted angular measures. Signed coordinates remain Lebesgue coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem radialOrbit_lintegral_eq {k:ℕ}(r:ℝ){f:Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂radialOrbit k r)=ENNReal.ofReal (r^(k+1))*
      ∫⁻ w:UnitSphere (k+2),f (r•(w:Euclidean (k+2))) ∂surfaceMeasure (k+2):=by
  unfold radialOrbit
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf (by fun_prop)]

theorem radialOrbit_lintegral_measurable {A:Type*}[MeasurableSpace A] {k:ℕ}
    {f:A×Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    Measurable (fun z:A×ℝ=>∫⁻ x,f (z.1,x) ∂radialOrbit k z.2):=by
  have E(z:A×ℝ): (∫⁻ x,f (z.1,x) ∂radialOrbit k z.2)=
      ENNReal.ofReal (z.2^(k+1))*(∫⁻ w:UnitSphere (k+2),
        f (z.1,z.2•(w:Euclidean (k+2))) ∂surfaceMeasure (k+2)):=
    radialOrbit_lintegral_eq _ (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [E]
  refine Measurable.mul (by fun_prop) ?_
  have hG:Measurable (fun p:(A×ℝ)×UnitSphere (k+2)=>
      f (p.1.1,p.1.2•(p.2:Euclidean (k+2)))):=
    hf.comp ((measurable_fst.fst).prodMk (by fun_prop))
  exact hG.lintegral_prod_right'

/-- True one-block polar coarea for any nonnegative measurable input. -/
theorem lintegral_radialOrbit {k:ℕ}{f:Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x)=∫⁻ r in Ioi (0:ℝ),∫⁻ x,f x ∂radialOrbit k r:=by
  let d:=k+2
  let E:=Euclidean d
  let e:=homeomorphUnitSphereProd E
  let F:=fun p:UnitSphere d×Ioi (0:ℝ)=>f (e.symm p).val
  have hF:Measurable F:=by unfold F;fun_prop
  have hE:MeasurePreserving e ((volume:Measure E).comap Subtype.val)
      ((surfaceMeasure d).prod (Measure.volumeIoiPow (k+1))):=by
    simpa [d,E] using (volume:Measure E).measurePreserving_homeomorphUnitSphereProd
  calc
    _=∫⁻ x:({(0:E)}ᶜ:Set E),f x.val ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻ p,F p ∂(surfaceMeasure d).prod (Measure.volumeIoiPow (k+1)):=by
      rw [←hE.lintegral_comp hF];apply lintegral_congr
      intro x;change f x.val=f (e.symm (e x)).val;rw [e.symm_apply_apply]
    _=∫⁻ r:Ioi (0:ℝ),(∫⁻ w:UnitSphere d,f ((r:ℝ)•(w:E)) ∂surfaceMeasure d)
        ∂Measure.volumeIoiPow (k+1):=by rw [lintegral_prod_symm _ hF.aemeasurable];rfl
    _=_:=by
      have hG:Measurable (fun p:Ioi (0:ℝ)×UnitSphere d=>f ((p.1:ℝ)•(p.2:E))):=
        hf.comp (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)).measurable)
      have hm:Measurable (fun r:Ioi (0:ℝ)=>∫⁻ w:UnitSphere d,f ((r:ℝ)•(w:E)) ∂surfaceMeasure d):=
        hG.lintegral_prod_right'
      rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
      simp_rw [radialOrbit_lintegral_eq _ hf]
      exact lintegral_subtype_comap (μ:=volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)
        (fun s:ℝ=>ENNReal.ofReal (s^(k+1))*(∫⁻ w:UnitSphere d,f (s•(w:E)) ∂surfaceMeasure d))

/-- The coarea formula for two positive-radius Euclidean blocks. -/
theorem lintegral_double_radialOrbit {k l:ℕ}
    {f:Euclidean (k+2)×Euclidean (l+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂(volume.prod volume))=
      ∫⁻ r in Ioi (0:ℝ),∫⁻ s in Ioi (0:ℝ),
        ∫⁻ x,f x ∂(radialOrbit k r).prod (radialOrbit l s):=by
  let A:=Euclidean (k+2)
  let B:=Euclidean (l+2)
  let F:=fun z:A×ℝ=>∫⁻ y,f (z.1,y) ∂radialOrbit l z.2
  have hFm:Measurable F:=radialOrbit_lintegral_measurable hf
  let τ:=volume.restrict (Ioi (0:ℝ))
  have Fm(s:ℝ):Measurable (fun x:A=>F (x,s)):=hFm.comp (measurable_id.prodMk measurable_const)
  have hFm2:Measurable (fun z:ℝ×ℝ=>∫⁻ x,F (x,z.2) ∂radialOrbit k z.1):=by
    have H:=radialOrbit_lintegral_measurable (k:=k) (A:=ℝ)
      (hFm.comp measurable_swap)
    exact H.comp measurable_swap
  calc
    _=∫⁻ x:A,∫⁻ y:B,f (x,y):=lintegral_prod _ hf.aemeasurable
    _=∫⁻ x:A,∫⁻ s,F (x,s) ∂τ:=by
      apply lintegral_congr;intro x
      exact lintegral_radialOrbit (hf.comp (measurable_const.prodMk measurable_id))
    _=∫⁻ s,(∫⁻ x:A,F (x,s)) ∂τ:=lintegral_lintegral_swap (f:=fun x s=>F (x,s)) hFm.aemeasurable
    _=∫⁻ s,∫⁻ r,(∫⁻ x:A,F (x,s) ∂radialOrbit k r) ∂τ ∂τ:=by
      apply lintegral_congr;intro s
      exact lintegral_radialOrbit (Fm s)
    _=∫⁻ r,∫⁻ s,(∫⁻ x:A,F (x,s) ∂radialOrbit k r) ∂τ ∂τ:=
      lintegral_lintegral_swap (f:=fun s r=>∫⁻ x:A,F (x,s) ∂radialOrbit k r) (hFm2.comp measurable_swap).aemeasurable
    _=_:=by
      apply lintegral_congr;intro r
      apply lintegral_congr;intro s
      unfold F
      exact (lintegral_prod (μ:=radialOrbit k r) (ν:=radialOrbit l s) _ hf.aemeasurable).symm

/-- A true signed first coordinate and one radial block. -/
theorem lintegral_signed_radialOrbit {k:ℕ}{f:ℝ×Euclidean (k+2)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂(volume.prod volume))=
      ∫⁻ s:ℝ,∫⁻ r in Ioi (0:ℝ),∫⁻ x,f x ∂(Measure.dirac s).prod (radialOrbit k r):=by
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  rw [lintegral_radialOrbit (f:=fun y=>f (s,y)) (hf.comp (measurable_const.prodMk measurable_id))]
  apply lintegral_congr
  intro r
  rw [lintegral_prod _ hf.aemeasurable,lintegral_dirac]

/-- A true signed final coordinate and one radial block. -/
theorem lintegral_radialOrbit_signed {k:ℕ}{f:Euclidean (k+2)×ℝ→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x ∂(volume.prod volume))=
      ∫⁻ r in Ioi (0:ℝ),∫⁻ s:ℝ,∫⁻ x,f x ∂(radialOrbit k r).prod (Measure.dirac s):=by
  rw [lintegral_prod _ hf.aemeasurable]
  have hm:Measurable (fun x:Euclidean (k+2)=>∫⁻ s:ℝ,f (x,s)):=hf.lintegral_prod_right'
  rw [lintegral_radialOrbit hm]
  apply lintegral_congr
  intro r
  rw [lintegral_lintegral_swap (f:=fun x s=>f (x,s)) hf.aemeasurable]
  apply lintegral_congr
  intro s
  rw [lintegral_prod_symm _ hf.aemeasurable,lintegral_dirac]

/-- The actual support radius of a nonzero-radius angular measure. -/
theorem radialOrbit_ae_norm (k:ℕ){r:ℝ}(hr:0<r):
    ∀ᵐ x ∂radialOrbit k r,‖x‖=r:=by
  unfold radialOrbit
  apply Measure.ae_smul_measure _ _
  rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards with w
  have h:‖(w:Euclidean (k+2))‖=1:=by simp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,h,mul_one]

theorem radialInverseOrbit_ae_norm (k:ℕ){r:ℝ}(hr:0<r):
    ∀ᵐ x ∂radialInverseOrbit k r,‖x‖=r:=by
  rw [radialInverseOrbit_eq k hr]
  exact Measure.ae_smul_measure (radialOrbit_ae_norm k hr) _

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
