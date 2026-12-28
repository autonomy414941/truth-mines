module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global minorization and Doeblin's theorem

The one-step whole-space minorization in Meyn and Tweedie,
*Markov Chains and Stochastic Stability*, Theorem 16.2.4 (16.20), gives
uniform geometric convergence. The proof below uses the split kernel
and works on arbitrary measurable spaces, with no countability or topology.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The subprobability kernel left by the common part of all transitions. -/
def doeblinResidual (P : Kernel X X) (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ∀ x, ν ≤ P x) : Kernel X X where
  toFun x := P x - ν
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA => by
    simp_rw [Measure.sub_apply hA (hν _)]
    exact (P.measurable_coe hA).sub measurable_const

theorem doeblinResidual_add (P : Kernel X X) (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ∀ x, ν ≤ P x) :
    doeblinResidual P ν hν + Kernel.const X ν = P := by
  ext x A hA
  change ((P x - ν) + ν) A = P x A
  rw [Measure.sub_add_cancel_of_le (hν x)]

theorem doeblinResidual_mass (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ∀ x, ν ≤ P x) (x : X) :
    doeblinResidual P ν hν x univ = 1 - ν univ := by
  change (P x - ν) univ = _
  rw [Measure.sub_apply MeasurableSet.univ (hν x), measure_univ]

private theorem pow_mass (R : Kernel X X) (r : ℝ≥0∞)
    (hR : ∀ x, R x univ = r) (n : ℕ) (x : X) :
    (R^n) x univ = r^n := by
  induction n with
  | zero =>
    change Kernel.id x univ = _
    rw [Kernel.id_apply, pow_zero, measure_univ]
  | succ n ih =>
    rw [show n+1=1+n by omega, Kernel.pow_add, pow_one, pow_add, pow_one]
    change (R ∘ₖ (R^n)) x univ = r * r^n
    rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    simp_rw [hR, lintegral_const, ih]

private theorem split_pow (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ∀ x, ν ≤ P x) (n : ℕ) :
    ∃ τ : Measure X, P^n = doeblinResidual P ν hν ^ n + Kernel.const X τ := by
  let R := doeblinResidual P ν hν
  let r := 1 - ν univ
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨τ,hτ⟩ := ih
    refine ⟨r^n • ν + (P ∘ₘ τ), ?_⟩
    have hc : (Kernel.const X ν ∘ₖ (R^n)) = Kernel.const X (r^n • ν) := by
      apply DFunLike.coe_injective
      rw [Kernel.const_comp]
      funext x
      rw [pow_mass R r (doeblinResidual_mass P ν hν), Kernel.const_apply]
    have hR : R + Kernel.const X ν = P := doeblinResidual_add P ν hν
    calc
      P^(n+1) = P ∘ₖ (R^n + Kernel.const X τ) := by
        rw [show n+1=1+n by omega, Kernel.pow_add, pow_one, hτ]
      _ = (P ∘ₖ (R^n)) + Kernel.const X (P ∘ₘ τ) := by
        rw [Kernel.comp_add_right, Kernel.comp_const]
      _ = ((R ∘ₖ (R^n)) + (Kernel.const X ν ∘ₖ (R^n))) + Kernel.const X (P ∘ₘ τ) := by
        rw [← Kernel.comp_add_left, hR]
      _ = R^(n+1) + Kernel.const X (r^n • ν + (P ∘ₘ τ)) := by
        rw [hc, show n+1=1+n by omega, Kernel.pow_add, pow_one,
          add_assoc, ← Kernel.const_add]

/-- Every power of a stationary kernel preserves the same measure. -/
theorem kernel_pow_stationary (P : Kernel X X) (π : Measure X)
    (hπ : P ∘ₘ π = π) (n : ℕ) : (P^n) ∘ₘ π = π := by
  induction n with
  | zero => change Kernel.id ∘ₘ π = π; exact Measure.id_comp
  | succ n ih =>
    rw [show n+1=1+n by omega, Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih, hπ]

/-- Doeblin's uniform-ergodicity estimate for every measurable event and every
initial probability, given an invariant probability. The two inequalities
are the total-variation bound, with TV normalized as the supremum over events.
The minorizing measure may be any finite measure (not necessarily invariant). -/
theorem doeblin_uniform_ergodicity (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ∀ x, ν ≤ P x)
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {A : Set X}
    (_hA : MeasurableSet A) :
    ((P^n) ∘ₘ μ) A ≤ π A + (1 - ν univ)^n ∧
      π A ≤ ((P^n) ∘ₘ μ) A + (1 - ν univ)^n := by
  let R := doeblinResidual P ν hν
  let r := 1 - ν univ
  obtain ⟨τ,hτ⟩ := split_pow P ν hν n
  have hb (ζ : Measure X) [IsProbabilityMeasure ζ] : ((R^n) ∘ₘ ζ) univ = r^n := by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp_rw [pow_mass R r (doeblinResidual_mass P ν hν), lintegral_const,
      measure_univ, mul_one]
  have hsplit (ζ : Measure X) [IsProbabilityMeasure ζ] :
      (P^n) ∘ₘ ζ = (R^n) ∘ₘ ζ + τ := by
    rw [hτ, Measure.add_comp, Measure.const_comp, measure_univ, one_smul]
  have hμ := hsplit μ
  have hπ' := hsplit π
  rw [kernel_pow_stationary P π hπ n] at hπ'
  rw [hμ, hπ', Measure.add_apply, Measure.add_apply]
  have hμr : ((R^n) ∘ₘ μ) A ≤ r^n := (measure_mono (subset_univ A)).trans_eq (hb μ)
  have hπr : ((R^n) ∘ₘ π) A ≤ r^n := (measure_mono (subset_univ A)).trans_eq (hb π)
  constructor
  · calc
      _ ≤ r^n + τ A := add_le_add hμr le_rfl
      _ = τ A + r^n := add_comm _ _
      _ ≤ _ := add_le_add (le_add_left (le_refl (τ A))) le_rfl
  · calc
      _ ≤ r^n + τ A := add_le_add hπr le_rfl
      _ = τ A + r^n := add_comm _ _
      _ ≤ _ := add_le_add (le_add_left (le_refl (τ A))) le_rfl

/-- The minorization estimate is uniform in the initial law and the event,
with an error tending to zero when the common part has positive mass. -/
theorem doeblin_uniform_event_limit (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsFiniteMeasure ν] (hν : ∀ x, ν ≤ P x)
    (hpos : 0 < ν univ) (hle : ν univ ≤ 1)
    (π : Measure X) [IsProbabilityMeasure π] (hπ : P ∘ₘ π = π)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (μ : Measure X) [IsProbabilityMeasure μ]
      (A : Set X), MeasurableSet A →
      ((P^n) ∘ₘ μ) A ≤ π A + ε ∧ π A ≤ ((P^n) ∘ₘ μ) A + ε := by
  have hr : (1-ν univ : ℝ≥0∞) < 1 := by
    have h := ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top
    have hn := ENNReal.toReal_pos hpos.ne' (measure_ne_top ν univ)
    rw [← ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      ENNReal.one_ne_top, h, ENNReal.toReal_one]
    linarith
  have ht := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).eventually_lt_const hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ht
  refine ⟨N, fun n hn μ _ A hA => ?_⟩
  have h := doeblin_uniform_ergodicity P ν hν π hπ μ n hA
  exact ⟨h.1.trans (add_le_add le_rfl (hN n hn).le), h.2.trans (add_le_add le_rfl (hN n hn).le)⟩

end TruthMines.Core.Probability
