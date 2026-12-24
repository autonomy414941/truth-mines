module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Siegel
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroFreeRegion
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth

/-! # An ineffective zero-free region without an exceptional zero

Transfer real zeros at imprimitive levels to the native primitive
conductor using the finite Euler factors. Combine the genuine classical
zero-free region with the ineffective Siegel bound. Both inputs are
independent of the critical-line theorem in Core.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Finset Set
open scoped Classical

private theorem primitive_LFunction_zero_of_changeLevel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : χ.LFunction s = 0) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have he : χ.LFunction s =
      ψ.LFunction s * ∏ p ∈ q.primeFactors, (1-ψ p*(p:ℂ)^(-s)) := by
    simpa only [ψ,χ.changeLevel_primitiveCharacter] using
      LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := s) (.inr hs1)
  have hfactors : ∏ p ∈ q.primeFactors, (1-ψ p*(p:ℂ)^(-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
    have hp0 : 0 < (p:ℝ) := by linarith
    have hsmall : ‖ψ p*(p:ℂ)^(-s)‖ < 1 := by
      calc _ = ‖ψ p‖*‖(p:ℂ)^(-s)‖ := norm_mul _ _
        _ ≤ 1*‖(p:ℂ)^(-s)‖ := mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)
        _ = (p:ℝ)^(-s.re) := by rw [one_mul,←Complex.ofReal_natCast,
              norm_cpow_eq_rpow_re_of_pos hp0,Complex.neg_re]
        _ < 1 := by
          rw [Real.rpow_neg hp0.le,inv_lt_one₀ (Real.rpow_pos_of_pos hp0 s.re)]
          exact Real.one_lt_rpow hp1 hs
    intro h
    have he := (sub_eq_zero.mp h).symm
    rw [he,norm_one] at hsmall
    exact (lt_irrefl _ hsmall)
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_right hfactors

/-- Siegel's gap also applies at every positive imprimitive level of a
nonprincipal quadratic character; the primitive conductor divides the level. -/
theorem dirichlet_siegel_real_zero_gap_all_quadratic (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.IsQuadratic →
      ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 →
        c*(q:ℝ)^(-ε) ≤ 1-β := by
  obtain ⟨c,hc,hgap⟩ := dirichlet_siegel_real_zero_gap ε hε
  refine ⟨c,hc,?_⟩
  intro q _ χ hχ hquad β hβ0 hβ1 hz
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro h
    apply hχ
    rw [←χ.changeLevel_primitiveCharacter,show χ.primitiveCharacter = 1 from h,map_one]
  have hψquad : ψ.IsQuadratic := by
    rw [MulChar.isQuadratic_iff_sq_eq_one]
    apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
    rw [map_pow,show ψ = χ.primitiveCharacter from rfl,
      χ.changeLevel_primitiveCharacter,hquad.sq_eq_one,map_one]
  have hbne : (β:ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hzero : ψ.LFunction β = 0 :=
    primitive_LFunction_zero_of_changeLevel χ (by exact hβ0) hbne hz
  have hco : (0:ℝ) < χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
  have hle : (χ.conductor:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  calc _ ≤ c*(χ.conductor:ℝ)^(-ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hco hle (by linarith)) hc.le
    _ ≤ _ := hgap χ.conductor ψ χ.primitiveCharacter_isPrimitive hψ hψquad β hβ0 hβ1 hzero

/-- The conductor-dependent ineffective region removes even the possible real
quadratic exceptional zero. Its logarithmic width coefficient is absolute,
and its conductor-power coefficient depends only on the chosen exponent.
This is a region for the actual pole-free Dirichlet L-function, including
the regular point at one for principal characters. -/
theorem dirichlet_siegel_poleFree_zero_free :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        1-min (d/Real.log ((q:ℝ)*(|s.im|+2))) (c*(q:ℝ)^(-ε)) ≤ s.re →
        poleFreeLFunction χ s ≠ 0 := by
  obtain ⟨d₀,hd₀,hclass⟩ := dirichlet_classical_zero_free_region
  let d := min d₀ (Real.log 2/4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdd₀ : d ≤ d₀ := min_le_left _ _
  have hdlog : d ≤ Real.log 2/4 := min_le_right _ _
  refine ⟨d,hd,?_⟩
  intro ε hε
  obtain ⟨c₀,hc₀,hgap⟩ := dirichlet_siegel_real_zero_gap_all_quadratic ε hε
  refine ⟨c₀/2,by positivity,?_⟩
  intro q _ χ s hregion
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L := Real.log ((q:ℝ)*(|s.im|+2))
  have hlog : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    calc (2:ℝ) ≤ |s.im|+2 := by linarith [abs_nonneg s.im]
      _ = 1*(|s.im|+2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
  have hL : 0 < L := hlog2.trans_le hlog
  have hd1 : d/L ≤ 1/4 := (div_le_iff₀ hL).mpr (by linarith)
  have hs0 : 0 < s.re := by
    have hm := min_le_left (d/L) (c₀/2*(q:ℝ)^(-ε))
    change 1-min (d/L) (c₀/2*(q:ℝ)^(-ε)) ≤ s.re at hregion
    have hmin : min (d/L) (c₀/2*(q:ℝ)^(-ε)) ≤ 1/4 := hm.trans hd1
    linarith only [hregion,hmin]
  by_cases hs : 1 ≤ s.re
  · exact poleFreeLFunction_ne_zero_of_one_le_re χ hs
  have hs1 : s.re < 1 := lt_of_not_ge hs
  have hsne : s ≠ 1 := by rintro rfl; norm_num at hs1
  intro hzero
  have hz : χ.LFunction s = 0 := by
    by_cases hχ : χ = 1
    · subst χ
      rw [poleFreeLFunction,ite_eq_left rfl,LFunctionTrivChar₁,Function.update_of_ne hsne] at hzero
      change (s-1)*LFunction (1 : DirichletCharacter ℂ q) s = 0 at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hsne)
    · rwa [poleFreeLFunction,ite_eq_right hχ] at hzero
  have hnear : 1-d₀/L ≤ s.re := by
    have h := div_le_div_of_nonneg_right hdd₀ hL.le
    have hm := min_le_left (d/L) (c₀/2*(q:ℝ)^(-ε))
    change 1-min (d/L) (c₀/2*(q:ℝ)^(-ε)) ≤ s.re at hregion
    linarith
  obtain ⟨hχ,hquad,him,_⟩ := (hclass χ).1 s hs0 hs1 hz hnear
  have he : (s.re:ℂ) = s := by
    apply Complex.ext
    · simp
    · simpa using him.symm
  have hg := hgap q χ hχ hquad s.re hs0 hs1 (by rwa [he])
  have hm := min_le_right (d/L) (c₀/2*(q:ℝ)^(-ε))
  change 1-min (d/L) (c₀/2*(q:ℝ)^(-ε)) ≤ s.re at hregion
  have hp : 0 < (q:ℝ)^(-ε) := by positivity
  nlinarith [mul_pos hc₀ hp]

end TruthMines.Core.NumberTheory.Analytic
