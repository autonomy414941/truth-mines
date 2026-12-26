module

public import TruthMines.Results.PositiveTwists.FullSlope

/-! # Unconditional simultaneous interpolation with the prescribed real-place parameters -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

theorem eventually_large :
    ∀ᶠ b : ℕ in atTop, 7 ≤ b ∧ maxSlope + 2 ≤ (b:ℝ)/4 := by
  filter_upwards [eventually_ge_atTop 7,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4*(maxSlope + 2)))]
    with b hb he
  exact ⟨hb, by linarith⟩

theorem arch (hb : 7 ≤ b) (hb' : maxSlope + 2 ≤ (b:ℝ)/4)
    (Q : Quadratic ℓ) (E : Signs ℓ) :
    ∀ᶠ U : ℝ in atTop, E.rows.Arch (Real.log U) (E.rows.budget 3000) (ratioLog Q b U) := by
  obtain ⟨P,h⟩ := psi_bound
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (capacity b * P + Real.log ℓ.val / 2 + P))] with U hu hU
  have he (z : ℂ) (hz : -(3/20:ℝ) < z.re) : 0 < (1/2+z).re := by
    rw [add_re, div_ofNat_re, one_re]; linarith
  exact ⟨fun i z hz => (ratio_deriv Q i b U (he z hz)).differentiableAt,
    fun i z hz => ratio_conj Q i b U (he z hz), fun i _ => h.slope Q E hb hb' hu hU i⟩

theorem interpolate (hb : 7 ≤ b) (hb' : maxSlope + 2 ≤ (b:ℝ)/4)
    (Q : Quadratic ℓ) (E : Signs ℓ) :
    ∀ᶠ U : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ 1/10 →
      ∀ Z : Nat.Primes → Set ℂ, (∀ p, (Z p).Countable) →
      ∀ move : Bool, ∃ V Y,
        Parameters b Z V ∧ Local.System Q E (ratioLog Q b U) move a V Y := by
  filter_upwards [arch hb hb' Q E, Real.tendsto_log_atTop.eventually (Local.systems hb Q E)]
    with U ha hs
  exact hs _ ha

end Infinity

end TruthMines.Results.PositiveTwists
