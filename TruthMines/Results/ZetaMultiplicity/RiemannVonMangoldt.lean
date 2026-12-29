module

public import TruthMines.Results.ZetaMultiplicity.MainTerm
import TruthMines.Results.ZetaMultiplicity.Reflection
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import all TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal

/-! # The leading term in the Riemann–von Mangoldt formula for a number field -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma nonzero {s : ℂ} (h : 1 ≤ s.re) (hn : s ≠ 1) : completedZeta K s ≠ 0 := by
  let := Thesis.assemblyStepLTheory.{0}
  have hp := zero_lt_one.trans_le h
  rw [completed_eq K hp]
  exact mul_ne_zero (arch_ne K hp) (Arith.Prime.PIT.Analytic.nonvanishing K h hn)

theorem mult_eq (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    multiplicity K s = vanish (completedZeta K) s := by
  unfold multiplicity
  split
  next h => exact (vanish_completed K h.1).symm
  next h =>
    symm
    apply vanish_zero (completed_analytic K h₀ h₁)
    rcases lt_or_ge s.re 1 with ht | ht
    · rcases (le_of_not_gt fun hp => h ⟨hp, ht⟩).lt_or_eq with hs | hs
      · exact completed_left_ne K hs
      · exact reflection_edge K hs h₀ (nonzero K (by simp [hs]) (by simpa using h₀))
    · exact nonzero K ht h₁

/-- The nontrivial zeros in `|Im s| ≤ T`, counted with multiplicity,
have leading term `[K : ℚ] / π` on the `T log T` scale. -/
theorem riemannVonMangoldt :
    Tendsto (fun x => heightCount (multiplicity K) x / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / π)) :=
  height_limit_of_orders K (mult_eq K)

end TruthMines.ZetaMultiplicity
