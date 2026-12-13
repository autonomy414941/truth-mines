module

public import TruthMines.ZetaMultiplicity.RelativeOrders
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-! # Interpreting the integer order as the order of the analytic continuation -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M]

/-- Canonical meromorphic continuation of the ideal-counting series.
The value assigned at the simple pole is immaterial. -/
def zeta : ℂ → ℂ := (1 : Hecke M).L ∅

theorem zeta_analytic {s : ℂ} (h : s ≠ 1) : AnalyticAt ℂ (zeta M) s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact (1 : Hecke M).L_analyticAt ∅ (fun _ => h)

theorem zeta_eq {s : ℂ} (h : 1 < s.re) : zeta M s = dedekindZeta M s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact trivialL_eq_dedekindZeta M h

/-- All the local orders are finite. -/
theorem zeta_order (s : ℂ) : meromorphicOrderAt (zeta M) s = (zetaOrder M s : WithTop ℤ) := by
  let := Thesis.assemblyStepLTheory.{0}
  have hf : MeromorphicOn (zeta M) univ := (1 : Hecke M).L_meromorphicOn ∅
  have hn : meromorphicOrderAt (zeta M) 2 ≠ ⊤ := by
    have hz : zeta M 2 ≠ 0 := (1 : Hecke M).L_ne_zero ∅ (by norm_num)
    rw [(zeta_analytic M (by norm_num : (2 : ℂ) ≠ 1)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
    exact WithTop.zero_ne_top
  exact (WithTop.coe_untop₀_of_ne_top
    (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 2) (mem_univ s) hn)).symm

theorem order_zero_iff {s : ℂ} (h : s ≠ 1) : zetaOrder M s = 0 ↔ zeta M s ≠ 0 := by
  rw [← (zeta_analytic M h).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff, zeta_order,
    WithTop.coe_eq_zero]

end TruthMines.ZetaMultiplicity
