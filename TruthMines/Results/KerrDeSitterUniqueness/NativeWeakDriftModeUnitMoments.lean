/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakDriftModeZero
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
import Mathlib.Tactic

/-! # Vanishing from genuine weak scalar unit-slab moments

The classical representative preserves both moments by a.e. equality.
The one-dimensional endpoint estimate on each actual unit interval
gives a global bound, and the existing classical barrier applies.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem classical_unit_moment_bound {E:ℝ→ℝ} (hE:ContDiff ℝ 2 E)
    {N:ℝ}(hN:0≤N)(hm:∀s:ℝ,(∫x in Icc s (s+1),E x^2+(deriv E x)^2)≤N) :
    ∀s:ℝ,|E s|≤2*Real.sqrt N := by
  intro s
  have h1 : ContDiff ℝ 1 E := hE.of_le (by norm_num)
  have hd : Continuous (deriv E) := (contDiff_one_iff_deriv.mp h1).2
  have he2 : IntegrableOn (fun x=>E x^2) (Icc s (s+1)) volume :=
    intI (hE.continuous.pow 2) s (s+1)
  have hd2 : IntegrableOn (fun x=>(deriv E x)^2) (Icc s (s+1)) volume :=
    intI (hd.pow 2) s (s+1)
  have hm' := hm s
  rw [integral_add he2 hd2] at hm'
  have hA : (∫x in Icc s (s+1),E x^2)≤N :=
    (le_add_of_nonneg_right (integral_nonneg fun _=>sq_nonneg _)).trans hm'
  have hB : (∫x in Icc s (s+1),(deriv E x)^2)≤N :=
    (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)).trans hm'
  have hl1 {f:ℝ→ℝ}(hf:Continuous f)(hfN:(∫x in Icc s (s+1),(f x)^2)≤N) :
      (∫x in Icc s (s+1),|f x|)≤Real.sqrt N := by
    have H := line_sq_le hf.abs (fun _=>abs_nonneg _) (a:=s) (b:=s+1) (by linarith)
    rw [show s+1-s=1 by ring,one_mul] at H
    simp_rw [sq_abs] at H
    exact (Real.le_sqrt (integral_nonneg fun _=>abs_nonneg _) hN).2 (H.trans hfN)
  let V := ∫x in Icc s (s+1),|deriv E x|
  have hleft : s∈Icc s (s+1) := ⟨le_rfl,by linarith⟩
  have hp(x:ℝ)(hx:x∈Icc s (s+1)) : |E s|≤|E x|+V := by
    have H : |E s-E x|≤V :=
      line_oscillation hd (fun y=>(h1.differentiable (by simp) y).hasDerivAt) hleft hx
    have J := abs_add_le (E s-E x) (E x)
    rw [sub_add_cancel] at J
    linarith
  have hi1 := intI hE.continuous.abs s (s+1)
  have hi2 := intI (f:=fun _ :ℝ=>V) continuous_const s (s+1)
  have H := setIntegral_mono_on (intI (f:=fun _=>|E s|) continuous_const s (s+1))
    (hi1.add hi2) measurableSet_Icc hp
  change (∫x in Icc s (s+1),|E s|)≤∫x in Icc s (s+1),|E x|+V at H
  rw [integral_add hi1 hi2,constI (by linarith : s≤s+1),constI (by linarith : s≤s+1),
    show s+1-s=1 by ring,one_mul,one_mul] at H
  have HV : V≤Real.sqrt N := hl1 hd hB
  linarith [hl1 hE.continuous hA]

/-- Genuine uniform quadratic moments of the weak mode and its weak
derivative on all unit slabs suffice for a.e. vanishing. The classical
representative is bounded by the actual endpoint FTC estimate. -/
theorem bounded_weak_drift_positive_mode_zero_of_unit_sq_moments {lam N:ℝ}
    (hlam:3<lam)(hN:0≤N)
    (H h g:ℝ→ℝ) (hH:ContDiff ℝ ∞ H)(hpos:∀x,0<H x)
    (hdrift:∀x,|deriv H x/H x|≤2)
    (hi:∀s t:ℝ,s<t→Integrable h (slab s t))
    (gi:∀s t:ℝ,s<t→Integrable g (slab s t))
    (bal:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*h x ∂slab s t)=∫x,η x*g x ∂slab s t)
    (balF:∀s t:ℝ,s<t→∀η:ℝ→ℝ,ContDiff ℝ 1 η→tsupport η⊆Ioo s t→
      -(∫x,deriv η x*(H x*g x) ∂slab s t)=∫x,η x*(lam*H x*h x) ∂slab s t)
    (hm:∀s:ℝ,(∫x,h x^2+g x^2 ∂slab s (s+1))≤N) :
    h=ᵐ[volume] (fun _=>0) := by
  obtain ⟨E,hE,hAE,gAE,hEq⟩ := weak_drift_mode_classical_representative
    (lam:=lam) H h g hH hpos hi gi bal balF
  have hmE(s:ℝ) : (∫x in Icc s (s+1),E x^2+(deriv E x)^2)≤N := by
    have e : (fun x=>h x^2+g x^2)=ᵐ[volume] (fun x=>E x^2+(deriv E x)^2) := by
      filter_upwards [hAE,gAE] with x hx hg
      rw [hx,hg]
    have er : (fun x=>h x^2+g x^2)=ᵐ[slab s (s+1)] (fun x=>E x^2+(deriv E x)^2) :=
      ae_restrict_of_ae e
    rw [integral_Icc_eq_integral_Ioc,←show (slab s (s+1))=volume.restrict (Ioc s (s+1)) by rfl,
      ←integral_congr_ae er]
    exact hm s
  have hz : E=fun _=>0 :=
    bounded_drift_positive_mode_zero hlam hE (classical_unit_moment_bound hE hN hmE) hdrift hEq
  rwa [hz] at hAE

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
