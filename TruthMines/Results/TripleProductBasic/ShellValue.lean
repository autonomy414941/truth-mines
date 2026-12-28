/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ShellSupport

/-!
# Both integrals on the flag quotient

The smaller cone is only used when we later sum the norms across
shells. Every individual shell is regular without cone assumptions.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

namespace Lifts

variable (P : Parameters) {L : Flags v → Groups v} (hL : representatives v L) (t : Shell)

include h hw in
public lemma independent : descends v (kernel v χ F P α W) := by
  intro L L' hL hL' t b
  obtain ⟨u,m,k,he⟩ := frame_exists (L b)
  obtain ⟨u',m',k',he'⟩ := frame_exists (L' b)
  have hm := (flag_mem hL he m').mp ((flag_mem hL' he' m').mpr rfl)
  subst m'
  rw [he,he']
  by_cases hh : (Base.read t.T t.κ m).diagonal = m
  · rw [← hh]
    let x := Base.read t.T t.κ m
    exact ⟨(h.inner hw P x t.p u k).trans (h.inner hw P x t.p u' k').symm,
      (h.inner_norm hw P x t.p u k).trans (h.inner_norm hw P x t.p u' k').symm⟩
  · rw [h.kernel_zero P α W t u m k hh,h.kernel_zero P α W t u' m k' hh]
    exact ⟨rfl,rfl⟩

include h hw hL

public lemma shell :
    Integrable (fun b => ∫ a, kernel v χ F P α W t (L b) a ∂localMeasures v) (flagHaar v) ∧
    HasSum (fun l => zeta v χ (average (balanced v) A) P α W (t.point l,t.p))
      (shellIntegral v id L (kernel v χ F P α W) t) := by
  obtain ⟨hi,hs⟩ := t.integrate hL
    (fun g => ∫ a, kernel v χ F P α W t g a ∂localMeasures v)
    (fun l => prefactor P α W (t.point l) t.p * orbital v χ (average (balanced v) A) (t.point l) t.p)
    (fun l => h.inner hw P (t.point l) t.p) (h.window P α W t id rfl)
  simp only [Complex.real_smul,← mul_assoc,mass_prefactor] at hs
  exact ⟨hi,hs⟩

public lemma shell_norm :
    Integrable (fun b => ∫ a, ‖kernel v χ F P α W t (L b) a‖ ∂localMeasures v) (flagHaar v) ∧
    HasSum (fun l => ‖weight v P α W (t.point l) t.p‖ * fiberNorm v (average (balanced v) A) (t.point l))
      (shellIntegral v norm L (kernel v χ F P α W) t) := by
  obtain ⟨hi,hs⟩ := t.integrate hL
    (fun g => ∫ a, ‖kernel v χ F P α W t g a‖ ∂localMeasures v)
    (fun l => ‖prefactor P α W (t.point l) t.p‖ * fiberNorm v (average (balanced v) A) (t.point l))
    (fun l => h.inner_norm hw P (t.point l) t.p) (h.window P α W t norm (norm_zero))
  have he (x : Base) : mass v x.diagonal * ‖prefactor P α W x t.p‖ = ‖weight v P α W x t.p‖ := by
    rw [← mass_prefactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mass_nonneg v _)]
  simp only [smul_eq_mul,← mul_assoc,he] at hs
  exact ⟨hi,hs⟩

end Lifts

end TruthMines.Results.TripleProductBasic
