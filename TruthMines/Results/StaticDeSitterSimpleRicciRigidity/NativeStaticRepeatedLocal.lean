/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRepeatedSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Repeated-lower spectrum: local product structure equations

The conformal factor is the positive cubic root of the actual simple
largest eigenvalue. The first-order Cotton equations determine the
second fundamental form and lapse derivative on the original tangent
bundle before any orientation cover or global flow is taken. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

def staticWeylScale (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : M → ℝ :=
  fun p => staticWeylLargest S hgap p ^ (1/3 : ℝ)

theorem staticWeylScale_pos (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : 0 < staticWeylScale S hgap p :=
  Real.rpow_pos_of_pos (staticWeylLargest_pos S hgap p) _

theorem staticWeylScale_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticWeylScale S hgap) := by
  intro p
  exact (Real.contDiffAt_rpow_const_of_ne (p := (1/3:ℝ))
    (staticWeylLargest_pos S hgap p).ne').comp_contMDiffAt (staticWeylLargest_smooth S hgap p)

theorem staticWeylScale_differential (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u : TangentSpace I3 p) :
    mvfderiv I3 (staticWeylScale S hgap) p u / staticWeylScale S hgap p =
      mvfderiv I3 (staticWeylLargest S hgap) p u / (3 * staticWeylLargest S hgap p) := by
  let a := staticWeylLargest S hgap
  let r := fun x : ℝ => x ^ (1/3:ℝ)
  have ha : 0 < a p := staticWeylLargest_pos S hgap p
  have hr : HasDerivAt r ((1/3:ℝ)*(a p)^((1/3:ℝ)-1)) (a p) :=
    Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  have hd := (staticWeylLargest_smooth S hgap p).mdifferentiableAt (by simp)
  change (show ℝ from mfderiv I3 𝓘(ℝ,ℝ) (r ∘ a) p u) / r (a p) =
    mvfderiv I3 a p u / (3*a p)
  rw [mfderiv_comp_apply p hr.differentiableAt.mdifferentiableAt hd,
    mfderiv_eq_fderiv, hr.hasFDerivAt.fderiv]
  change (mvfderiv I3 a p u * ((1/3:ℝ)*(a p)^((1/3:ℝ)-1))) / r (a p) = _
  change _ / ((a p)^(1/3:ℝ)) = _
  rw [Real.rpow_sub ha, Real.rpow_one]
  field_simp [ha.ne', (Real.rpow_pos_of_pos ha (1/3:ℝ)).ne']

namespace StaticWeylFrame
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U) (hgap : HasSimpleLeastRicciSpectrum S)
  (he : ∀ q ∈ U, ∀ i, F.ell i q = staticWeylValues S hgap q i)
include he

theorem repeated_lower {p : M} (hp : p ∈ U) :
    F.ell 1 p = -F.ell 0 p/2 ∧ F.ell 2 p = -F.ell 0 p/2 := by
  have h := staticWeylValues_repeated S hgap p
  have hs := F.ell_sum hp
  rw [Fin.sum_univ_three, he p hp 0, he p hp 1, he p hp 2] at hs
  rw [he p hp 0, he p hp 1, he p hp 2]
  constructor <;> linarith

private theorem repeated_lower_rate (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (i : Fin 3) :
    F.directional i (F.ell 1) p = -F.directional i (F.ell 0) p/2 ∧
    F.directional i (F.ell 2) p = -F.directional i (F.ell 0) p/2 := by
  have hm := ((F.ell_smooth hU 0 p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I3 𝓘(ℝ,ℝ) (fun _ : M => -(1/2:ℝ)) p := mdifferentiableAt_const
  have H (j : Fin 3) (hj : j = 1 ∨ j = 2) :
      F.ell j =ᶠ[𝓝 p] (fun _ : M => -(1/2:ℝ)) * F.ell 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rcases hj with rfl|rfl
    · have h := (F.repeated_lower hgap he hq).1
      change F.ell 1 q = -(1/2:ℝ)*F.ell 0 q
      linarith
    · have h := (F.repeated_lower hgap he hq).2
      change F.ell 2 q = -(1/2:ℝ)*F.ell 0 q
      linarith
  have H' (j : Fin 3) (hj : j = 1 ∨ j = 2) :
      F.directional i (F.ell j) p = -F.directional i (F.ell 0) p/2 := by
    unfold directional
    rw [show mvfderiv I3 (F.ell j) p = mvfderiv I3 ((fun _ : M => -(1/2:ℝ)) * F.ell 0) p
      from (H j hj).mfderiv_eq, mvfderiv_mul hc hm, mvfderiv_const]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero]
    ring
  exact ⟨H' 1 (Or.inl rfl), H' 2 (Or.inr rfl)⟩

/-- The exact first-order identities in EZ2 §D Step3. The lapse is
positive here; its tangential derivative will be expressed without
division in the resulting field equations. -/
theorem repeated_coefficients (hU : IsOpen U) {p : M} (hp : p ∈ U) (hV : 0 < S.V p) :
    let d := fun i : Fin 3 => F.directional i (staticWeylScale S hgap) p / staticWeylScale S hgap p
    F.h 0 1 p = -d 0 ∧ F.h 0 2 p = -d 0 ∧
    F.v 1 p = -d 1 ∧ F.v 2 p = -d 2 ∧
    F.h 1 0 p = -d 1 ∧ F.h 2 0 p = -d 2 ∧
    F.connection 1 0 2 p = 0 ∧ F.connection 2 0 1 p = 0 := by
  let d := fun i : Fin 3 => F.directional i (staticWeylScale S hgap) p / staticWeylScale S hgap p
  change F.h 0 1 p = -d 0 ∧ F.h 0 2 p = -d 0 ∧
    F.v 1 p = -d 1 ∧ F.v 2 p = -d 2 ∧
    F.h 1 0 p = -d 1 ∧ F.h 2 0 p = -d 2 ∧
    F.connection 1 0 2 p = 0 ∧ F.connection 2 0 1 p = 0
  have ht : F.ell 0 =ᶠ[𝓝 p] staticWeylLargest S hgap := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (he q hq 0).trans (staticWeylValues_zero S hgap q)
  have htp := ht.eq_of_nhds
  have hpos : 0 < F.ell 0 p := htp ▸ staticWeylLargest_pos S hgap p
  have hd (i : Fin 3) : d i = F.directional i (F.ell 0) p / (3*F.ell 0 p) := by
    have hh := staticWeylScale_differential S hgap p (F.e i p)
    unfold directional d
    rw [show mvfderiv I3 (F.ell 0) p = mvfderiv I3 (staticWeylLargest S hgap) p from ht.mfderiv_eq,htp]
    exact hh
  obtain ⟨h₁,h₂⟩ := F.repeated_lower hgap he hp
  have hS (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    F.eigenvalue_directional hU hp hV hij hik hjk
  have h01 := hS 0 1 2 (by decide) (by decide) (by decide)
  have h02 := hS 0 2 1 (by decide) (by decide) (by decide)
  have h12 := hS 1 2 0 (by decide) (by decide) (by decide)
  have h21 := hS 2 1 0 (by decide) (by decide) (by decide)
  have h10 := hS 1 0 2 (by decide) (by decide) (by decide)
  have h20 := hS 2 0 1 (by decide) (by decide) (by decide)
  rw [(F.repeated_lower_rate hgap he hU hp 0).1,h₁,h₂] at h01
  rw [(F.repeated_lower_rate hgap he hU hp 0).2,h₁,h₂] at h02
  rw [(F.repeated_lower_rate hgap he hU hp 1).2,h₁,h₂] at h12
  rw [(F.repeated_lower_rate hgap he hU hp 2).1,h₁,h₂] at h21
  rw [h₁,h₂] at h10 h20
  have hv₁ : F.v 1 p * (3*F.ell 0 p) = -F.directional 1 (F.ell 0) p := by
    linear_combination -2*h12
  have hv₂ : F.v 2 p * (3*F.ell 0 p) = -F.directional 2 (F.ell 0) p := by
    linear_combination -2*h21
  have hC₁ := F.offDiagonal_Cotton hU hp hV (i:=0) (j:=1) (k:=2)
    (by decide) (by decide) (by decide)
  have hC₂ := F.offDiagonal_Cotton hU hp hV (i:=0) (j:=2) (k:=1)
    (by decide) (by decide) (by decide)
  rw [h₁,h₂] at hC₁ hC₂
  have hne : F.ell 0 p - -(F.ell 0 p)/2 ≠ 0 := by linarith
  have hc₁ : F.connection 1 0 2 p = 0 := by
    have h : (F.ell 0 p - -(F.ell 0 p)/2)*F.connection 1 0 2 p = 0 := by
      linear_combination -hC₁
    exact (mul_eq_zero.mp h).resolve_left hne
  have hc₂ : F.connection 2 0 1 p = 0 := by
    have h : (F.ell 0 p - -(F.ell 0 p)/2)*F.connection 2 0 1 p = 0 := by
      linear_combination -hC₂
    exact (mul_eq_zero.mp h).resolve_left hne
  have hn : 3*F.ell 0 p ≠ 0 := by positivity
  have H (x y : ℝ) (h : x*(3*F.ell 0 p) = -y) : x = -(y/(3*F.ell 0 p)) := by
    rw [← neg_div]
    exact (eq_div_iff hn).2 h
  simp only [hd]
  exact ⟨H _ _ (by linear_combination -2*h01), H _ _ (by linear_combination -2*h02),
    H _ _ hv₁, H _ _ hv₂, H _ _ (by linear_combination 2*h10-hv₁),
    H _ _ (by linear_combination 2*h20-hv₂), hc₁,hc₂⟩

/-- The actual decomposed covariant derivative of the unit top eigenline
in a local repeated-spectrum frame. -/
theorem repeated_covariant (hU : IsOpen U) {p : M} (hp : p ∈ U) (hV : 0 < S.V p)
    (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    let nu := F.e 0 p
    S.cov (F.e 0) p u =
      (S.g.form p nu u / r p) • riemannianGrad S.g r p -
        (mvfderiv I3 r p nu / r p) • u := by
  let r := staticWeylScale S hgap
  let nu := F.e 0 p
  let d := fun i : Fin 3 => F.directional i r p / r p
  let A := riemannianGrad S.g r p
  let L : TangentSpace I3 p →L[ℝ] TangentSpace I3 p :=
    ((r p)⁻¹ • S.g.form p nu).smulRight A - d 0 • ContinuousLinearMap.id ℝ _
  change S.cov (F.e 0) p u = (S.g.form p nu u / r p) • A - d 0 • u
  have hL (u : TangentSpace I3 p) : L u = (S.g.form p nu u / r p) • A - d 0 • u := by
    simp only [L,sub_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.id_apply]
    rw [div_eq_mul_inv, mul_comm (r p)⁻¹]
  obtain ⟨h01,h02,_,_,h10,h20,hC₁,hC₂⟩ := F.repeated_coefficients hgap he hU hp hV
  change F.h 0 1 p = -d 0 at h01
  change F.h 0 2 p = -d 0 at h02
  change F.h 1 0 p = -d 1 at h10
  change F.h 2 0 p = -d 2 at h20
  have hcomp (i j : Fin 3) : F.connection i 0 j p =
      (if i = 0 then d j else 0) - d 0 * (if i = j then 1 else 0) := by
    fin_cases i <;> fin_cases j <;>
      simp [F.connection_diag_zero hU hp, hC₁,hC₂]
    · rw [F.connection_skew hU hp 0 0 1]
      change -F.h 1 0 p = _
      linarith
    · rw [F.connection_skew hU hp 0 0 2]
      change -F.h 2 0 p = _
      linarith
    · exact h01
    · exact h02
  have hb (i j : Fin 3) : S.g.form p (S.cov (F.e 0) p (F.e i p)) (F.e j p) =
      S.g.form p (L (F.e i p)) (F.e j p) := by
    rw [hL]
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    change F.connection i 0 j p = _ * S.g.form p A (F.e j p) - _
    rw [hcomp, show S.g.form p A (F.e j p) = F.directional j r p from
      riemannianGrad_pair S.g r p (F.e j p)]
    change _ = (S.g.form p (F.e 0 p) (F.e i p) / r p)* F.directional j r p -
      d 0 * S.g.form p (F.e i p) (F.e j p)
    rw [F.orthonormal p hp, F.orthonormal p hp]
    by_cases hi : i = 0
    · simp [hi, d]
      ring
    · simp [hi, Ne.symm hi]
  have hb' (i : Fin 3) : S.cov (F.e 0) p (F.e i p) = L (F.e i p) := by
    calc
      _ = ∑ j, S.g.form p (S.cov (F.e 0) p (F.e i p)) (F.e j p) • F.e j p :=
        (F.sum_frame p hp _).symm
      _ = ∑ j, S.g.form p (L (F.e i p)) (F.e j p) • F.e j p :=
        Finset.sum_congr rfl (fun j _ => by rw [hb i j])
      _ = _ := F.sum_frame p hp _
  rw [← hL]
  calc
    _ = S.cov (F.e 0) p (∑ i, S.g.form p u (F.e i p) • F.e i p) := by rw [F.sum_frame p hp u]
    _ = L (∑ i, S.g.form p u (F.e i p) • F.e i p) := by simp only [map_sum,map_smul,hb']
    _ = _ := by rw [F.sum_frame p hp u]

/-- The actual lapse-scale product has no transverse differential.
The equality is deliberately written without division by the lapse. -/
theorem repeated_lapse_scale (hU : IsOpen U) {p : M} (hp : p ∈ U) (hV : 0 < S.V p)
    (u : TangentSpace I3 p) :
    let r := staticWeylScale S hgap
    let nu := F.e 0 p
    mvfderiv I3 (S.V * r) p u =
      (mvfderiv I3 (S.V * r) p nu) * S.g.form p nu u := by
  let r := staticWeylScale S hgap
  let nu := F.e 0 p
  change mvfderiv I3 (S.V*r) p u = _
  have hr := (staticWeylScale_smooth S hgap p).mdifferentiableAt (by simp)
  have hVp := (S.V_smooth p).mdifferentiableAt (by simp)
  obtain ⟨_,_,hv₁,hv₂,_,_,_,_⟩ := F.repeated_coefficients hgap he hU hp hV
  have hzero (i : Fin 3) (hi : i = 1 ∨ i = 2) :
      mvfderiv I3 (S.V*r) p (F.e i p) = 0 := by
    have hv : F.v i p = -(F.directional i r p / r p) := by
      rcases hi with rfl|rfl
      · exact hv₁
      · exact hv₂
    unfold v at hv
    have h := (div_eq_iff hV.ne').mp hv
    rw [mvfderiv_mul hVp hr]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change S.V p * F.directional i r p + r p * F.directional i S.V p = 0
    rw [h]
    have hrp : r p ≠ 0 := (staticWeylScale_pos S hgap p).ne'
    field_simp [hrp]
    ring
  have hb (i : Fin 3) :
      mvfderiv I3 (S.V*r) p (F.e i p) =
        mvfderiv I3 (S.V*r) p nu * S.g.form p nu (F.e i p) := by
    change _ = _ * S.g.form p (F.e 0 p) (F.e i p)
    rw [F.orthonormal p hp]
    fin_cases i <;> simp [nu,hzero 1 (Or.inl rfl),hzero 2 (Or.inr rfl)]
  calc
    _ = mvfderiv I3 (S.V*r) p (∑ i, S.g.form p u (F.e i p) • F.e i p) :=
      congrArg (mvfderiv I3 (S.V*r) p) (F.sum_frame p hp u).symm
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,hb]
      calc
        _ = ∑ i, mvfderiv I3 (S.V*r) p nu *
            (S.g.form p nu (F.e i p)*S.g.form p u (F.e i p)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.mul_sum, ← F.frame_pair_sum hp nu u]

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
