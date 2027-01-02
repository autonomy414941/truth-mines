/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The horizon no-strut ODE

The scalar end of BY3 §3.1 Step 4: integrate the genuine radius ODE
twice and exclude nonconstant positive umbilic potentials on smooth
two-pole profiles by the endpoint perfect-square identity. A polar
profile must be produced by the geometric argument; none is assumed
to exist on the given static shell here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

def staticHorizonPoleCubic (Λ E₀ E₁ x : ℝ) : ℝ :=
  -(Λ/3)*x^3 + 2*E₀*x^2 - E₁*x - 1

theorem staticHorizonPoleCubic_deriv (Λ E₀ E₁ x : ℝ) :
    deriv (staticHorizonPoleCubic Λ E₀ E₁) x = -Λ*x^2 + 4*E₀*x-E₁ := by
  unfold staticHorizonPoleCubic
  have h := ((((hasDerivAt_id x).pow 3).const_mul (-(Λ/3))).add
    (((hasDerivAt_id x).pow 2).const_mul (2*E₀))).sub
      ((hasDerivAt_id x).const_mul E₁)
  have hh := (h.sub_const (1:ℝ)).deriv
  change deriv (fun y : ℝ => -(Λ/3)*y^3+2*E₀*y^2-E₁*y-1) x = _ at hh
  rw [hh]
  norm_num
  ring

private theorem pole_constant_on_closed {L : ℝ} (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 L))
    (hd : ∀ s ∈ Ioo 0 L, HasDerivAt f 0 s) :
    ∀ s ∈ Icc 0 L, f s = f 0 := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h|h
  · rw [← h]
  have hsub : Icc 0 s ⊆ Icc 0 L := fun t ht => ⟨ht.1,ht.2.trans hs.2⟩
  obtain ⟨t,ht,hf⟩ := exists_deriv_eq_slope f h (hc.mono hsub) (by
    intro t ht
    exact (hd t ⟨ht.1,ht.2.trans_le hs.2⟩).differentiableAt.differentiableWithinAt)
  rw [(hd t ⟨ht.1,ht.2.trans_le hs.2⟩).deriv,sub_zero] at hf
  have hz := (div_eq_zero_iff).mp hf.symm
  rcases hz with hz|hz
  · exact sub_eq_zero.mp hz
  · exact (h.ne' hz).elim

/-- The two genuine first integrals hold on the entire closed pole
interval. The endpoint values are the actual continuous derivatives. -/
theorem staticHorizon_pole_first_integrals {L Λ C : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hcover : Icc 0 L ⊆ U)
    (u R : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u U) (hR : ContDiffOn ℝ 2 R U)
    (hpos : ∀ s ∈ Icc 0 L, 0 < u s)
    (hdu : ∀ s ∈ Ioo 0 L, deriv u s = C*R s)
    (hdd : ∀ s ∈ Ioo 0 L, deriv (deriv R) s = -(Λ/3 + ((u s)^3)⁻¹)*R s) :
    ∃ E₀ E₁ : ℝ, ∀ s ∈ Icc 0 L,
      C*deriv R s + Λ/3*u s - 1/(2*(u s)^2) = E₀ ∧
      u s * C^2 * R s^2 = staticHorizonPoleCubic Λ E₀ E₁ (u s) := by
  have huc (s : ℝ) (hs : s ∈ Icc 0 L) : ContDiffAt ℝ 2 u s :=
    (hu s (hcover hs)).contDiffAt (hU.mem_nhds (hcover hs))
  have hRc (s : ℝ) (hs : s ∈ Icc 0 L) : ContDiffAt ℝ 2 R s :=
    (hR s (hcover hs)).contDiffAt (hU.mem_nhds (hcover hs))
  let A := fun s => C*deriv R s + Λ/3*u s - 1/(2*(u s)^2)
  have hAc : ContinuousOn A (Icc 0 L) := by
    intro s hs
    have hu0 := hpos s hs
    have hu' := (huc s hs).continuousAt
    have hR' := ((hRc s hs).derivWithin (m := 1) le_rfl).continuousAt
    exact (((hR'.const_mul C).add (hu'.const_mul (Λ/3))).sub
      (continuousAt_const.div ((hu'.pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hu0.ne')))).continuousWithinAt
  have hAd (s : ℝ) (hs : s ∈ Ioo 0 L) : HasDerivAt A 0 s := by
    have huc' := ((huc s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
    have hRc' := (((hRc s (Ioo_subset_Icc_self hs)).derivWithin (m := 1) le_rfl).differentiableAt
      (by norm_num)).hasDerivAt
    have hne : u s ≠ 0 := (hpos s (Ioo_subset_Icc_self hs)).ne'
    have hd := ((hRc'.const_mul C).add (huc'.const_mul (Λ/3))).sub
      ((hasDerivAt_const s (1:ℝ)).div ((huc'.pow 2).const_mul 2) (by change 2*(u s)^2 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hne)))
    convert hd using 1
    simp only [Pi.pow_apply,hdu s hs,hdd s hs]
    field_simp [hne]
    ring
  let E₀ := A 0
  have hAeq := pole_constant_on_closed A hAc hAd
  let B := fun s => C^2*R s^2 + Λ/3*u s^2 - 2*E₀*u s + (u s)⁻¹
  have hBc : ContinuousOn B (Icc 0 L) := by
    intro s hs
    have hu' := (huc s hs).continuousAt
    have hR' := (hRc s hs).continuousAt
    exact ((((hR'.pow 2).const_mul (C^2)).add ((hu'.pow 2).const_mul (Λ/3))).sub
      (hu'.const_mul (2*E₀))).add (hu'.inv₀ (hpos s hs).ne') |>.continuousWithinAt
  have hBd (s : ℝ) (hs : s ∈ Ioo 0 L) : HasDerivAt B 0 s := by
    have hu' := ((huc s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
    have hR' := ((hRc s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
    have hne : u s ≠ 0 := (hpos s (Ioo_subset_Icc_self hs)).ne'
    have hd := ((((hR'.pow 2).const_mul (C^2)).add ((hu'.pow 2).const_mul (Λ/3))).sub
      (hu'.const_mul (2*E₀))).add (hu'.inv hne)
    convert hd using 1
    rw [hdu s hs]
    symm
    have hA := hAeq s (Ioo_subset_Icc_self hs)
    change C*deriv R s + Λ/3*u s - 1/(2*(u s)^2) = E₀ at hA
    calc
      _  = (2*C*R s)*(C*deriv R s + Λ/3*u s - 1/(2*(u s)^2) - E₀) := by
        field_simp [hne]
        ring
      _ = 0 := by rw [hA,sub_self,mul_zero]
  let E₁ := -B 0
  have hBeq := pole_constant_on_closed B hBc hBd
  refine ⟨E₀,E₁,fun s hs => ⟨hAeq s hs,?_⟩⟩
  have h := hBeq s hs
  have hE : B 0 = -E₁ := by simp [E₁]
  have hu0 : u s ≠ 0 := (hpos s hs).ne'
  calc
    _ = u s * (B s - Λ/3*u s^2+2*E₀*u s-(u s)⁻¹) := by
      unfold B
      ring
    _ = _ := by
      rw [h,hE]
      unfold staticHorizonPoleCubic
      field_simp [hu0]
      ring

/-- The exact perfect-square root identity, independent of the
cosmological constant. The roots are distinct and positive. -/
theorem staticHorizon_pole_perfect_square {Λ E₀ E₁ a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hA : staticHorizonPoleCubic Λ E₀ E₁ a = 0)
    (hB : staticHorizonPoleCubic Λ E₀ E₁ b = 0) :
    deriv (staticHorizonPoleCubic Λ E₀ E₁) a / a +
      deriv (staticHorizonPoleCubic Λ E₀ E₁) b / b = (a-b)^2/(a^2*b^2) := by
  have hb : 0 < b := ha.trans hab
  have hrootDiv (x : ℝ) (hx : 0 < x) (hr : staticHorizonPoleCubic Λ E₀ E₁ x=0) :
      -(Λ/3)*x^2+2*E₀*x-E₁-x⁻¹=0 := by
    calc
      _ = staticHorizonPoleCubic Λ E₀ E₁ x/x := by
        unfold staticHorizonPoleCubic
        field_simp [hx.ne']
      _ = 0 := by rw [hr,zero_div]
  have h₁ := hrootDiv a ha hA
  have h₂ := hrootDiv b hb hB
  have hE : 2*E₀ = Λ/3*(a+b) - 1/(a*b) := by
    have h : (b-a)*(2*E₀ - (Λ/3*(a+b) - 1/(a*b))) = 0 := by
      calc
        _ = (-(Λ/3)*b^2+2*E₀*b-E₁-b⁻¹) -
            (-(Λ/3)*a^2+2*E₀*a-E₁-a⁻¹) := by
              field_simp [ha.ne',hb.ne']
              ring
        _ = 0 := by rw [h₁,h₂,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab.ne'))
  have hratio (x : ℝ) (hx : 0 < x) (hroot : staticHorizonPoleCubic Λ E₀ E₁ x=0) :
      deriv (staticHorizonPoleCubic Λ E₀ E₁) x/x =
        2*E₀-2*Λ/3*x+1/x^2 := by
    have hh : deriv (staticHorizonPoleCubic Λ E₀ E₁) x/x -
        (2*E₀-2*Λ/3*x+1/x^2) = staticHorizonPoleCubic Λ E₀ E₁ x/x^2 := by
      rw [staticHorizonPoleCubic_deriv]
      unfold staticHorizonPoleCubic
      field_simp [hx.ne']
      ring
    rw [hroot,zero_div] at hh
    exact sub_eq_zero.mp hh
  rw [hratio a ha hA,hratio b hb hB]
  calc
    _ = 2*(2*E₀)-2*Λ/3*(a+b)+1/a^2+1/b^2 := by ring
    _ = _ := by rw [hE]; field_simp [ha.ne',hb.ne']; ring

/-- Smooth no-strut pole data and a strictly increasing positive
umbilic potential cannot obey the prescribed curvature law.
The hypotheses are the actual polar ODE and elementary flatness,
not an asserted polar description of an arbitrary surface. -/
theorem staticHorizon_no_strut_profiles {L Λ C : ℝ} {U : Set ℝ}
    (hL : 0 < L) (hC : 0 < C)
    (hU : IsOpen U) (hcover : Icc 0 L ⊆ U)
    (u R : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u U) (hR : ContDiffOn ℝ 2 R U)
    (hpos : ∀ s ∈ Icc 0 L, 0 < u s) (hRpos : ∀ s ∈ Ioo 0 L, 0 < R s)
    (hR0 : R 0 = 0) (hRL : R L = 0) (hD0 : deriv R 0 = 1) (hDL : deriv R L = -1)
    (hdu : ∀ s ∈ Ioo 0 L, deriv u s = C*R s)
    (hdd : ∀ s ∈ Ioo 0 L, deriv (deriv R) s = -(Λ/3 + ((u s)^3)⁻¹)*R s) :
    False := by
  obtain ⟨E₀,E₁,hE⟩ := staticHorizon_pole_first_integrals hU hcover u R hu hR hpos hdu hdd
  let a := u 0
  let b := u L
  have hs0 : 0 ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
  have hsL : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  have ha : 0 < a := hpos 0 hs0
  have hb : 0 < b := hpos L hsL
  have hmono : StrictMonoOn u (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hu.continuousOn.mono hcover)
    intro s hs
    rw [interior_Icc] at hs
    rw [hdu s hs]
    exact mul_pos hC (hRpos s hs)
  have hab : a < b := hmono hs0 hsL hL
  have hA := (hE 0 hs0).2
  have hB := (hE L hsL).2
  rw [hR0] at hA
  rw [hRL] at hB
  simp at hA hB
  have h₀ := (hE 0 hs0).1
  have h₁ := (hE L hsL).1
  rw [hD0,mul_one] at h₀
  rw [hDL,mul_neg_one] at h₁
  have hratio (x d : ℝ) (hx : 0 < x) (hroot : staticHorizonPoleCubic Λ E₀ E₁ x=0)
      (hE : C*d+Λ/3*x-1/(2*x^2)=E₀) :
      deriv (staticHorizonPoleCubic Λ E₀ E₁) x/x = 2*C*d := by
    have hh : deriv (staticHorizonPoleCubic Λ E₀ E₁) x/x -
        (2*E₀-2*Λ/3*x+1/x^2) = staticHorizonPoleCubic Λ E₀ E₁ x/x^2 := by
      rw [staticHorizonPoleCubic_deriv]
      unfold staticHorizonPoleCubic
      field_simp [hx.ne']
      ring
    rw [hroot,zero_div] at hh
    rw [sub_eq_zero.mp hh,← hE]
    field_simp [hx.ne']
    ring
  have hsq := staticHorizon_pole_perfect_square ha hab hA.symm hB.symm
  rw [hratio a 1 ha hA.symm (by simpa [a] using h₀),
    hratio b (-1) hb hB.symm (by simpa [b] using h₁)] at hsq
  have hstrict : 0 < (a-b)^2/(a^2*b^2) := by
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne))
      (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb))
  linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
