/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianMetricLower5
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma meridianOrbitMixed_eq_zero_of_reflection
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ c a b α : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t))
    (hα : c-α=α) (i : Fin 2) : meridianOrbitMixed5 S g α i=0 := by
  have h := meridianOrbitMixed_reflect D hrefl α i
  rw [hα] at h
  linarith

lemma meridianOrbitGram_zero_row_col {S : CompactT2HorizonShell3} {g : Sym2Field5} {α : ℝ}
    {i : Fin 2} (h : orbitGenerator4 i (S.meridianArc α)=0) (j : Fin 2) :
    meridianOrbitGram5 S g α i j=0 ∧ meridianOrbitGram5 S g α j i=0 := by
  have hzero : embed4_5 0 (0:Vec4)=0 := by ext k; fin_cases k <;> rfl
  unfold meridianOrbitGram5
  rw [h,hzero]
  simp [bilinForm5]

/-- The cubic cancellation is a consequence of the actual circle
isotropy, not a hypothesis about a smooth angular gauge. -/
lemma meridianHorizontalNumerator_deriv_zero_of_reflection
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ c a b α : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t))
    (hα : c-α=α) (hcol : orbitGenerator4 0 (S.meridianArc α)=0 ∨
      orbitGenerator4 1 (S.meridianArc α)=0)
    (i : Fin 2) : deriv (fun t => meridianHorizontalNumerator5 S g t i) α=0 := by
  let H := meridianOrbitGram5 S g
  let C := meridianOrbitMixed5 S g
  have hC (i : Fin 2) : C α i=0 :=
    meridianOrbitMixed_eq_zero_of_reflection D hrefl hα i
  have hHd (i j : Fin 2) : DifferentiableAt ℝ (fun t => H t i j) α :=
    (meridianOrbitGram5_smooth D.vacuum i j).differentiable (by simp) α
  have hCd (i : Fin 2) : DifferentiableAt ℝ (fun t => C t i) α :=
    (meridianOrbitMixed5_smooth D.vacuum i).differentiable (by simp) α
  have h₀ : deriv (fun t => meridianHorizontalNumerator5 S g t 0) α=
      H α 1 1*deriv (fun t => C t 0) α-H α 0 1*deriv (fun t => C t 1) α := by
    have he : (fun α => meridianHorizontalNumerator5 S g α 0)=
        fun t => H t 1 1*C t 0-H t 0 1*C t 1 :=
      funext fun t => (meridianHorizontalNumerator_formula S g t).1
    have hh := (((hHd 1 1).hasDerivAt.mul (hCd 0).hasDerivAt).sub
      ((hHd 0 1).hasDerivAt.mul (hCd 1).hasDerivAt)).deriv
    change deriv (fun t=>H t 1 1*C t 0-H t 0 1*C t 1) α=_ at hh
    rw [he,hh,hC 0,hC 1]
    ring
  have h₁ : deriv (fun t => meridianHorizontalNumerator5 S g t 1) α=
      H α 0 0*deriv (fun t => C t 1) α-H α 1 0*deriv (fun t => C t 0) α := by
    have he : (fun α => meridianHorizontalNumerator5 S g α 1)=
        fun t => H t 0 0*C t 1-H t 1 0*C t 0 :=
      funext fun t => (meridianHorizontalNumerator_formula S g t).2
    have hh := (((hHd 0 0).hasDerivAt.mul (hCd 1).hasDerivAt).sub
      ((hHd 1 0).hasDerivAt.mul (hCd 0).hasDerivAt)).deriv
    change deriv (fun t=>H t 0 0*C t 1-H t 1 0*C t 0) α=_ at hh
    rw [he,hh,hC 0,hC 1]
    ring
  rcases hcol with h|h
  · have hr (j : Fin 2) : H α 0 j=0 := (meridianOrbitGram_zero_row_col (g:=g) h j).1
    have hs (j : Fin 2) : H α j 0=0 := (meridianOrbitGram_zero_row_col (g:=g) h j).2
    have hd : deriv (fun t => C t 0) α=0 := meridianOrbitMixed_deriv_zero_at_collapsed D h
    fin_cases i
    · change deriv (fun t=>meridianHorizontalNumerator5 S g t 0) α=0
      rw [h₀,hd,hr 1,mul_zero,zero_mul,sub_zero]
    · change deriv (fun t=>meridianHorizontalNumerator5 S g t 1) α=0
      rw [h₁,hr 0,hs 1,zero_mul,zero_mul,sub_self]
  · have hr (j : Fin 2) : H α 1 j=0 := (meridianOrbitGram_zero_row_col (g:=g) h j).1
    have hs (j : Fin 2) : H α j 1=0 := (meridianOrbitGram_zero_row_col (g:=g) h j).2
    have hd : deriv (fun t => C t 1) α=0 := meridianOrbitMixed_deriv_zero_at_collapsed D h
    fin_cases i
    · change deriv (fun t=>meridianHorizontalNumerator5 S g t 0) α=0
      rw [h₀,hr 1,hs 0,zero_mul,zero_mul,sub_self]
    · change deriv (fun t=>meridianHorizontalNumerator5 S g t 1) α=0
      rw [h₁,hd,hr 0,mul_zero,zero_mul,sub_zero]

lemma meridianOrbitGram_det_zero_of_collapsed
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {α : ℝ}
    (h : orbitGenerator4 0 (S.meridianArc α)=0 ∨ orbitGenerator4 1 (S.meridianArc α)=0) :
    (meridianOrbitGram5 S g α).det=0 := by
  rw [Matrix.det_fin_two]
  rcases h with h|h
  · rw [(meridianOrbitGram_zero_row_col (g:=g) h 0).1,
      (meridianOrbitGram_zero_row_col (g:=g) h 1).1,zero_mul,zero_mul,sub_self]
  · rw [(meridianOrbitGram_zero_row_col (g:=g) h 1).1,
      (meridianOrbitGram_zero_row_col (g:=g) h 0).1,mul_zero,mul_zero,sub_self]

/-- The two stereographic half-angle coordinates cover both axes with no
division by an unknown metric-dependent quantity. -/
def meridianPoleAngle (lower : Bool) (t : ℝ) : ℝ :=
  if lower then Real.pi-2*Real.arctan t else 2*Real.arctan t

lemma meridianPoleAngle_smooth (lower : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (meridianPoleAngle lower) := by
  cases lower
  · change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>2*Real.arctan t)
    exact contDiff_const.mul Real.contDiff_arctan
  · change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ=>Real.pi-2*Real.arctan t)
    exact contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)

lemma meridianPoleAngle_zero (lower : Bool) :
    meridianPoleAngle lower 0=if lower then Real.pi else 0 := by cases lower <;> simp [meridianPoleAngle]

lemma meridianPoleAngle_reflect (lower : Bool) (t : ℝ) :
    meridianPoleAngle lower (-t) =
      (if lower then 2*Real.pi else 0)-meridianPoleAngle lower t := by
  cases lower <;> simp [meridianPoleAngle,Real.arctan_neg]
  all_goals ring

lemma meridianPoleAngle_belt {lower : Bool} {t : ℝ} (ht : 0<t) :
    meridianPoleAngle lower t ∈ Ioo (0:ℝ) Real.pi := by
  have hp := Real.arctan_pos.mpr ht
  have hl := Real.arctan_lt_pi_div_two t
  cases lower <;> simp [meridianPoleAngle]
  all_goals constructor <;> linarith

lemma sin_meridianPoleAngle (lower : Bool) (t : ℝ) :
    Real.sin (meridianPoleAngle lower t)=2*t/(1+t^2) := by
  have he : Real.sin (2*Real.arctan t)=2*t/(1+t^2) := by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    have hh : 0<1+t^2 := by positivity
    field_simp [Real.sqrt_ne_zero'.mpr hh]
    rw [Real.sq_sqrt hh.le]
  cases lower <;> simp [meridianPoleAngle,Real.sin_pi_sub,he]

lemma cos_meridianPoleAngle (lower : Bool) (t : ℝ) :
    Real.cos (meridianPoleAngle lower t)=
      if lower then -(1-t^2)/(1+t^2) else (1-t^2)/(1+t^2) := by
  have he : Real.cos (2*Real.arctan t)=(1-t^2)/(1+t^2) := by
    rw [Real.cos_two_mul,Real.cos_arctan,div_pow,one_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  cases lower <;> simp [meridianPoleAngle,Real.cos_pi_sub,he]
  all_goals ring

lemma meridianPoleAngle_reflection_data (S : CompactT2HorizonShell3) (lower : Bool) :
    ∃ a b : ℝ,∀ t,S.meridianArc ((if lower then 2*Real.pi else 0)-t)=
      rotT2_4 a b (S.meridianArc t) := by
  cases lower
  · exact ⟨0,Real.pi,fun t => by simpa using S.meridianArc_even_zero t⟩
  · exact S.meridianArc_even_pi

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
