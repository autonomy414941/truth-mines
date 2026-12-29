module

public import TruthMines.Results.MahlerPeriods.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Germs with coefficients in a prescribed field

These germs are closed under differentiation, products and composition.
For composition it suffices to induct on the requested derivative order,
using the chain rule once and the product rule for the remaining orders.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology FormalMultilinearSeries

/-- An analytic function whose Taylor coefficients at `a` belong to `K`.
We use derivatives to avoid factorials in the closure lemmas. -/
structure TaylorOver (K : Subfield ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f a
  coeff : ∀ n, iteratedDeriv n f a ∈ K

variable {K : Subfield ℂ} {a : ℂ} {f g : ℂ → ℂ}

variable {F : IntermediateField ℚ ℂ}

theorem algebraicTaylor_iff : AlgebraicTaylor f F ↔ TaylorOver F.toSubfield 0 f := by
  constructor
  · rintro ⟨p, hp, hc⟩
    have hf : AnalyticAt ℂ f 0 := ⟨_, hp⟩
    refine ⟨hf, fun n => ?_⟩
    have h := hc n
    rw [hp.eq_formalMultilinearSeries hf.hasFPowerSeriesAt, coeff_ofScalars] at h
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change iteratedDeriv n f 0 ∈ F
    simpa only [div_mul_cancel₀ _ hfac] using
      mul_mem h (natCast_mem F n.factorial)
  · intro h
    refine ⟨_, h.analytic.hasFPowerSeriesAt, fun n => ?_⟩
    rw [coeff_ofScalars]
    exact F.div_mem (h.coeff n) (natCast_mem _ _)

namespace TaylorOver

theorem value (h : TaylorOver K a f) : f a ∈ K := by simpa using h.coeff 0

theorem deriv (h : TaylorOver K a f) : TaylorOver K a (deriv f) :=
  ⟨h.analytic.deriv, fun n => by rw [← iteratedDeriv_succ']; exact h.coeff _⟩

theorem const {c : ℂ} (hc : c ∈ K) : TaylorOver K a (fun _ => c) := by
  refine ⟨analyticAt_const, fun n => ?_⟩
  rw [iteratedDeriv_const]
  split
  · exact hc
  · exact zero_mem _

theorem add (h : TaylorOver K a f) (j : TaylorOver K a g) : TaylorOver K a (f + g) := by
  refine ⟨h.analytic.add j.analytic, fun n => ?_⟩
  rw [iteratedDeriv_add h.analytic.contDiffAt j.analytic.contDiffAt]
  exact add_mem (h.coeff _) (j.coeff _)

theorem mul (h : TaylorOver K a f) (j : TaylorOver K a g) : TaylorOver K a (f * g) := by
  refine ⟨h.analytic.mul j.analytic, fun n => ?_⟩
  rw [iteratedDeriv_mul h.analytic.contDiffAt j.analytic.contDiffAt]
  exact K.sum_mem fun i _ => mul_mem (mul_mem (natCast_mem _ _) (h.coeff _)) (j.coeff _)

theorem comp (h : TaylorOver K (g a) f) (j : TaylorOver K a g) :
    TaylorOver K a (f ∘ g) := by
  refine ⟨h.analytic.comp j.analytic, fun n => ?_⟩
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => rw [iteratedDeriv_zero]; exact h.value
    | succ n =>
      have he : _root_.deriv (f ∘ g) =ᶠ[𝓝 a] (_root_.deriv f ∘ g) * _root_.deriv g := by
        filter_upwards [j.analytic.eventually_analyticAt,
          j.analytic.continuousAt.eventually h.analytic.eventually_analyticAt] with z hg hf
        exact (hf.differentiableAt.hasDerivAt.comp z hg.differentiableAt.hasDerivAt).deriv
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq,
        iteratedDeriv_mul (h.analytic.deriv.comp j.analytic).contDiffAt j.analytic.deriv.contDiffAt]
      refine K.sum_mem fun i hi => mul_mem (mul_mem (natCast_mem _ _) ?_) (j.deriv.coeff _)
      exact ih i (Finset.mem_range.mp hi) h.deriv

end TaylorOver

theorem AlgebraicTaylor.deriv (h : AlgebraicTaylor f F) : AlgebraicTaylor (deriv f) F :=
  algebraicTaylor_iff.mpr (algebraicTaylor_iff.mp h).deriv

end TruthMines.MahlerPeriods
