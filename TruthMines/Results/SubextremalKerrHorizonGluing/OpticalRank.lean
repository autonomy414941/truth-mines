module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nondegenerate lapse control for the two optical endpoint quantities

At a strictly expanding reference solution, differentiation of the
Raychaudhuri equation with respect to the logarithmic lapse gives a
two-dimensional input system. The input is a derivative of a compactly
supported lapse perturbation. An adjoint trajectory annihilating all
such inputs must vanish: a shear-free point fixes one constant, and a
point with strictly positive shear energy fixes the other. This is the
rank mechanism of Czimek, arXiv:2610.35836, §7.2.

The argument uses the actual expansion and the adjoint of the true
optical matrix, rather than postulating invertibility of a Gramian.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

private lemma const_on_interval_of_derivative_zero {f : ℝ→ℝ} {a b : ℝ}
    (h : ∀ t∈Icc a b,HasDerivAt f 0 t)
    {t u : ℝ} (ht : t∈Icc a b) (hu : u∈Icc a b) :
    f t=f u := by
  have hsub : uIcc t u ⊆ Icc a b := by
    intro v hv
    rw [uIcc] at hv
    exact ⟨(le_min ht.1 hu.1).trans hv.1,hv.2.trans (max_le ht.2 hu.2)⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=f) (f':=fun _=>0) (fun v hv=>h v (hsub hv))
    (intervalIntegrable_const (c:=(0:ℝ)))
  simpa using (sub_eq_zero.mp (by simpa using he.symm : f u-f t=0)).symm

/-- A nonzero adjoint covector cannot annihilate every compactly
supported logarithmic lapse input on a shear pulse plus a gap. -/
theorem lapse_adjoint_nonvanishing {a b : ℝ}
    {φ p e om la1 la2 : ℝ→ℝ}
    (hφ : ∀ t∈Icc a b,HasDerivAt φ (p t) t)
    (hφp : ∀ t∈Icc a b,0<φ t)
    (hpp : ∀ t∈Icc a b,0<p t)
    (hom : Continuous om)
    (h₁ : ∀ t∈Icc a b,HasDerivAt la1 (e t*la2 t) t)
    (h₂ : ∀ t∈Icc a b,HasDerivAt la2 (-la1 t-2*om t*la2 t) t)
    {r s : ℝ} (hr : r∈Icc a b) (hs : s∈Icc a b)
    (he₀ : e r=0) (he₁ : e s≠0)
    (horth : ∀ t∈Icc a b,p t*la1 t+e t*φ t*la2 t=0) :
    ∀ t∈Icc a b,la1 t=0 ∧ la2 t=0 := by
  have hla1 (t : ℝ) (ht : t∈Icc a b) : la1 t=0 := by
    have hr₁ := horth r hr
    rw [he₀,zero_mul,zero_mul,add_zero] at hr₁
    have hz := (mul_eq_zero.mp hr₁).resolve_left (hpp r hr).ne'
    have he := const_on_interval_of_derivative_zero
      (f:=fun v=>φ v*la1 v) (a:=a) (b:=b) (fun v hv=>by
        convert (hφ v hv).mul (h₁ v hv) using 1
        linarith only [horth v hv,show φ v*(e v*la2 v)=e v*φ v*la2 v by ring])
      ht hr
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (hφp t ht).ne'
  have hla2s : la2 s=0 := by
    have h := horth s hs
    rw [hla1 s hs,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero he₁ (hφp s hs).ne')
  let A (t : ℝ) := ∫ v in a..t,2*om v
  have hAd (t : ℝ) : HasDerivAt A (2*om t) t := by
    have h := hom.const_mul 2
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  intro t ht
  refine ⟨hla1 t ht,?_⟩
  have h := const_on_interval_of_derivative_zero (f:=fun v=>Real.exp (A v)*la2 v)
    (a:=a) (b:=b) (fun v hv=>by
      have hd := ((hAd v).exp).mul (h₂ v hv)
      convert hd using 1
      rw [hla1 v hv]
      ring) ht hs
  rw [hla2s,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

/-- The adjoint response to a logarithmic lapse perturbation is
orthogonal to every compact time derivative only if the usual
two-component instantaneous sensitivity is constant. Its derivative
is exactly minus twice the expression in `lapse_adjoint_nonvanishing`.
This identity is the input to the positive Gramian construction. -/
theorem lapse_adjoint_sensitivity_deriv {p e φ om la1 la2 : ℝ→ℝ} {t : ℝ}
    (hp : HasDerivAt p (2*om t*p t-e t*φ t) t)
    (h₂ : HasDerivAt la2 (-la1 t-2*om t*la2 t) t) :
    HasDerivAt (fun v=>2*p v*la2 v)
      (-2*(p t*la1 t+e t*φ t*la2 t)) t := by
  convert (hp.const_mul 2).mul h₂ using 1 <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Optics
