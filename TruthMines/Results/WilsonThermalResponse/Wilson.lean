module

public import TruthMines.Results.WilsonThermalResponse.Budget
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

open TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonTransfer

variable (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {b : ℝ}

/-- Extension by zero only at zero period, which is excluded in the results below. -/
def logPartition (b : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    let _ : NeZero n := ⟨h.ne'⟩
    Real.log (partitionFunction 2 (Fin.cons n S) b)
  else 0

/-- Signed difference of log Wilson partition functions. -/
def profile (b : ℝ) (m t : ℕ) : ℝ :=
  logPartition S b t - (t : ℝ) / m * logPartition S b m

theorem logPartition_eq (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n) :
    logPartition S b n = Real.log ((WilsonThermal.transfer 2 S hb).Z n) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [WilsonThermal.Z_eq]
  exact dite_eq_left hn

theorem profile_eq (hb : 0 ≤ b) {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    profile S b m t = contrast (WilsonThermal.transfer 2 S hb) m t := by
  unfold profile contrast
  rw [logPartition_eq S hb ht, logPartition_eq S hb hm]

/-- A bound for every physical spectral direction summed over integer time periods.
The interval is at fixed spatial size. -/
theorem wilson_budget (hb : 0 ≤ b)
    {k n m : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hn : n ≤ m)
    {δ : ℝ} (hd : 0 ≤ δ) (χ : ℝ → ℝ) (hc : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ x, δ < x → χ x = 0) :
    let P := WilsonThermal.transfer 2 S hb
    ∃ v : P.Index, 0 < P.value v ∧ (∀ i, P.value i ≤ P.value v) ∧
      ∑ t ∈ Finset.Ico k n, χ (profile S b m t) * normalizedCost P v t ≤ 2 * δ := by
  let P := WilsonThermal.transfer 2 S hb
  obtain ⟨v,hv,htop⟩ := P.exists_top
  refine ⟨v,hv,htop,?_⟩
  refine le_trans ?_ (deficit_budget P hv htop hk hkn hn hd χ hc hs)
  apply Finset.sum_le_sum
  intro t ht
  rw [profile_eq S hb (by omega : 0 < m) (hk.trans_le (Finset.mem_Ico.mp ht).1)]

end TruthMines.Results.WilsonThermalResponse
