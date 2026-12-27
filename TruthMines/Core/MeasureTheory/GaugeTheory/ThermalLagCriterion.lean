module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagGram
public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagVacuum

/-!
# A necessary family of periodic lag inequalities for one small trace ratio

Inputs use the early and late observed lags on a finite cylinder,
a Gram upper bound on the earlier one, and vanishing one-point
functions. No chosen vacuum component appears in the statement.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

variable {K : Type*} [Fintype K] {A : K → H →L[ℂ] H} {B r : K → ℝ} {ρ : ℝ}

structure LagData (p i d : ℕ) (A : K → H →L[ℂ] H) (B r : K → ℝ) (ρ : ℝ) : Prop where
  delays : 2*(i+d) ≤ p
  symm : ∀ a, T.ReversibleEntries (A a)
  pos : ∀ a, 0 < B a
  nonneg : ∀ a, 0 ≤ r a
  gram : T.GramBound p i A B
  later : ∀ a, r a^d * B a * (1 + ρ^(p-2*(i+d))) + ρ^p*‖A a‖^2 ≤ T.lag p (i+d) (A a)

theorem lag_criterion (hd : 0 < d) (ht : d ≤ t) (hp : i+t < p)
    (hρ : 0 ≤ ρ) (hx : ρ^t < 1) (hc : T.defect t ≤ twoMode (ρ^t))
    (hm : ∀ a m, 0 < m → T.mean (t*m) 0 (A a) = 0)
    (h : T.LagData p i d A B r ρ) : ∑ a, r a^t ≤ ρ^t := by
  have ht' := hd.trans_le ht
  obtain ⟨o,ho,he⟩ := T.excitation_of_defect ht' hx hc
  have hv (a) := T.leg_diag_zero ho ht' (he.trans_lt hx) (hm a)
  have hs := T.packed_gram (by omega : i < p) o h.pos hv h.gram
  exact (T.lag_test hs ho hd ht hp h.delays hρ he h.symm h.pos h.nonneg
    (T.gram_diagonal h.gram) h.later).trans he

theorem lag_obstruction (hd : 0 < d) (ht : d ≤ t) (hp : i+t < p)
    (hρ : 0 ≤ ρ) (hx : ρ^t < 1)
    (hm : ∀ a m, 0 < m → T.mean (t*m) 0 (A a) = 0)
    (h : T.LagData p i d A B r ρ) (hs : ρ^t < ∑ a, r a^t) :
    twoMode (ρ^t) < T.defect t := by
  exact lt_of_not_ge fun hc => hs.not_ge (T.lag_criterion hd ht hp hρ hx hc hm h)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
