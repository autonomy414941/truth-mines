module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RightFraction
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# One-sided logarithmic derivative estimates for the classical zero-free region

The actual poles of the logarithmic derivative have positive real part to the right
of the critical strip. Keep any finite set of nearby zeros and discard the others
in the correct inequality direction. This is valid at every positive modulus,
including imprimitive characters.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set Filter Topology
open scoped Classical

/-- The real contribution of the pole at one, present exactly for a principal character. -/
noncomputable def dirichletPrincipalLogPole {N : ℕ} (χ : DirichletCharacter ℂ N)
    (s : ℂ) : ℝ := by
  classical
  exact if χ = 1 then ((s-1)⁻¹).re else 0

/-- The principal-pole correction before taking real parts. -/
theorem logDeriv_poleFree_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (poleFreeLFunction χ) s =
      logDeriv (LFunction χ) s + (if χ = 1 then (s-1)⁻¹ else 0) := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hL := LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N) (.inr h1) hs.le
    have he : poleFreeLFunction (1 : DirichletCharacter ℂ N) =ᶠ[𝓝 s]
        (fun w : ℂ => w-1) * LFunction (1 : DirichletCharacter ℂ N) := by
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw
      simp [poleFreeLFunction,LFunctionTrivChar₁,Function.update_of_ne hw,LFunctionTrivChar]
    rw [(logDeriv_congr_nhds he).self_of_nhds,
      logDeriv_mul (f := fun w : ℂ => w-1) s (sub_ne_zero.mpr h1) hL (by fun_prop)
        (differentiableAt_LFunction _ s (.inl h1))]
    simp [logDeriv_apply,add_comm]
  · simp [poleFreeLFunction,hχ]

private theorem logDeriv_poleFree_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (logDeriv (poleFreeLFunction χ) s).re =
      (logDeriv (LFunction χ) s).re + dirichletPrincipalLogPole χ s := by
  classical
  rw [logDeriv_poleFree_eq χ hs,add_re]
  split_ifs <;> simp_all [dirichletPrincipalLogPole]

/-- A nonnegative multiplicity gives exactly the usual real zero kernel. -/
theorem real_zero_kernel_eq (m : ℕ) (s z : ℂ) :
    ((m : ℂ)/(s-z)).re = (m : ℝ)*(s.re-z.re)/Complex.normSq (s-z) := by
  simp [Complex.div_re,sub_re]

/-- The real part of the pole term is nonnegative strictly to the right of its zero. -/
theorem real_zero_kernel_nonneg (m : ℕ) {s z : ℂ} (h : z.re ≤ s.re) :
    0 ≤ ((m:ℂ)/(s-z)).re := by
  rw [real_zero_kernel_eq]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) (Complex.normSq_nonneg _)

/-- The conductor-uniform one-sided logarithmic derivative estimate with any chosen actual
zeros in the fixed right-hand disc retained. In particular, no primitive-character hypothesis
is required to apply it to a squared character or a product of lifted characters. -/
theorem dirichlet_neg_re_logDeriv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ∀ E : Finset ℂ,
        (∀ z ∈ E, 0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
          z ∈ closedBall (dirichletZeroCenter s.im) (7/4)) →
      -(logDeriv (LFunction χ) s).re ≤
        dirichletPrincipalLogPole χ s + C*Real.log ((N:ℝ)*(|s.im|+2)) -
        ∑ z ∈ E, ((dirichletNontrivialZeroOrder χ z:ℂ)/(s-z)).re := by
  classical
  let d := Real.log (30/29 : ℝ)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let A := 224 * (1 + Real.log 14 / d)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨12*A,by positivity,?_⟩
  intro N _ χ s hσ hσ' E hE
  let f := poleFreeLFunction χ
  let S := dirichletRightDiskZeros χ s.im
  let m := analyticOrderNatAt f
  let B := dirichletWindowLog N s.im
  have hc : f (dirichletZeroCenter s.im) ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by simp)
  have hs (w) : w ∈ S ↔ w ∈ closedBall (dirichletZeroCenter s.im) (7/4) ∧ f w = 0 :=
    mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc
  have hfs : f s ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ hσ.le
  obtain ⟨hloc,hmass⟩ := poleFree_disc_fraction_right χ s (by linarith) hσ' hfs
  change ‖logDeriv f s - ∑ w ∈ S,(m w:ℂ)/(s-w)‖ ≤
    224*(B+(∑ w ∈ S,(m w:ℝ))*Real.log 14) at hloc
  change (∑ w ∈ S,(m w:ℝ)) ≤ B/d at hmass
  have hbound : ‖logDeriv f s - ∑ w ∈ S,(m w:ℂ)/(s-w)‖ ≤
      (12*A)*Real.log ((N:ℝ)*(|s.im|+2)) := by
    calc _ ≤ 224*(B+(B/d)*Real.log 14) := hloc.trans (by gcongr)
      _ = A*B := by dsimp [A]; ring
      _ ≤ A*(12*Real.log ((N:ℝ)*(|s.im|+2))) :=
        mul_le_mul_of_nonneg_left (dirichletWindowLog_le_log s.im) hA.le
      _ = _ := by ring
  have hlow := (neg_le_abs ((logDeriv f s - ∑ w ∈ S,(m w:ℂ)/(s-w)).re)).trans
    ((Complex.abs_re_le_norm _).trans hbound)
  rw [sub_re,Complex.re_sum] at hlow
  have hES : E ⊆ S := by
    intro z hz
    obtain ⟨_,h1,hz0,hball⟩ := hE z hz
    exact (hs z).mpr ⟨hball,(poleFree_eq_zero_iff_strip χ h1).mpr hz0⟩
  have hnonneg (w) (hw : w ∈ S) : 0 ≤ ((m w:ℂ)/(s-w)).re := by
    have hβ : w.re < 1 := lt_of_not_ge fun h => (poleFreeLFunction_ne_zero_of_one_le_re χ h) ((hs w).mp hw).2
    exact real_zero_kernel_nonneg _ (by linarith)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hES
    (fun w hw _ => hnonneg w hw)
  have hmE : (∑ w ∈ E,((m w:ℂ)/(s-w)).re) =
      ∑ w ∈ E,((dirichletNontrivialZeroOrder χ w:ℂ)/(s-w)).re := by
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨h0,h1,_,_⟩ := hE w hw
    rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]
  rw [hmE] at hsub
  change -( (logDeriv (poleFreeLFunction χ) s).re - _) ≤ _ at hlow
  rw [logDeriv_poleFree_re χ hσ] at hlow
  linarith only [hlow, hsub]

end TruthMines.Core.NumberTheory.Analytic
