-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Def
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! Interface between the engine and consequences. -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

/-- Quantitative measure for logarithms of algebraic numbers close to one.
(The multiplicative independence hypothesis also holds if the logarithms
are rationally independent.) -/
def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (_ : 0 < s) (a : Fin s → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ (a i)) →
    (∀ i, ‖a i - 1‖ < ((p : ℝ) ^ 4)⁻¹) →
    (∀ n : Fin s → ℤ, ∏ i, a i ^ n i = 1 → n = 0) →
    ∀ d : ℕ, 2 ≤ d →
    ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 →
      A.totalDegree ≤ d → (∀ m, ‖A.coeff m‖ ≤ H) →
      H ^ (-C) ≤ ‖MvPolynomial.aeval (PadicComplex.log ∘ a) A‖

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

noncomputable section
namespace PadicComplex

lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]

end PadicComplex

namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- The local quantitative estimate applies after rescaling, for any finite
linearly independent list of algebraic logarithms. -/
theorem rescale_bound (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    ∃ m : Fin s → ℕ, (∀ i, 0 < m i) ∧
      ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ,
        A ≠ 0 → A.totalDegree ≤ d → (∀ k, ‖A.coeff k‖ ≤ H) →
        H ^ (-C) ≤ ‖aeval (fun i => (m i : ℂ_[p]) * log (a i)) A‖ := by
  have hp' := hp.out.pos
  have hr : 0 < ((p : ℝ)^4)⁻¹ := by positivity
  choose m hm z hz using fun i => exists_power_close (hne i) hr
  let b (i : Fin s) := a i ^ m i * (p : ℂ_[p]) ^ z i
  have bne (i) : b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hne i)) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne'))
  have bl (i) : log (b i) = m i * log (a i) :=
    (isLog p).balanced (hne i) (m i) (z i)
  have balg (i) : IsAlgebraic ℚ (b i) :=
    mem_algebraicClosure_iff.mp (mul_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (halg i)) _) (zpow_mem (natCast_mem _ _) _))
  have bindep (n : Fin s → ℤ) (hn : ∏ i, b i ^ n i = 1) : n = 0 := by
    have hen := congrArg log hn
    rw [log_prod (fun i _ => zpow_ne_zero (n i) (bne i)), log_one] at hen
    funext i
    have hi := Fintype.linearIndependent_iff.mp hli (fun i => (n i : ℚ) * m i)
    have hne' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    refine Int.cast_eq_zero.mp ((mul_eq_zero.mp (hi ?_ i)).resolve_right hne')
    simpa [log_zpow, bl, Algebra.smul_def, mul_assoc] using hen
  refine ⟨m, hm, fun d => ?_⟩
  obtain ⟨C, Cpos, hC⟩ := h p s hs b balg hz bindep (max 2 d) (le_max_left ..)
  rw [← show log ∘ b = _ from funext bl]
  exact ⟨C, Cpos, fun H hH A hA hd => hC H hH A hA (hd.trans (le_max_right ..))⟩

end

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
