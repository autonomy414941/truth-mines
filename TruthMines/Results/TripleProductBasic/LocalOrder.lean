/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Local
import TruthMines.Core.NumberTheory.Arith.Thesis.Psi

/-!
# Powers of the uniformizer and angular integration

The valuation step in the norm on the completion need not be the
residue cardinal. The two are kept separate throughout.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

public lemma scale_exists : Nonempty (Scale v) := by
  obtain ⟨a,ha⟩ := Place.exists_dual_radius v
  exact ⟨a,ha⟩

public lemma q_ne_zero : q v ≠ 0 := by
  have h := NumberField.HeightOneSpectrum.one_lt_absNorm v
  unfold q
  exact_mod_cast (Nat.zero_lt_one.trans h).ne'

public lemma rootQ_pos : 1 < rootQ v := by
  have h : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  simpa only [rootQ,Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one h

public lemma rootQ_sq : (rootQ v : ℂ) ^ 2 = q v :=
  TruthMines.Core.NumberTheory.Automorphic.residueCardSqrt_sq v

public lemma norm_power (n : ℤ) : ‖power v n‖ = v.step ^ (-n) := by
  unfold power
  rw [v.norm_eq,v.ord_zpow,v.ord_uniformizer,mul_one]

public lemma norm_entry (n : ℤ) (a : Angular v) : ‖entry v n a‖ = v.step ^ (-n) := by
  rw [entry,norm_mul,norm_power,(Place.mem_subgroup_fin v a.val).mp a.property,mul_one]

public lemma step_cmp (n m : ℤ) : v.step ^ n ≤ v.step ^ m ↔ n ≤ m :=
  (zpow_right_strictMono₀ v.one_lt_step).le_iff_le

public lemma norm_fiber (x : Base) (w : Angles v) (i : B) :
    ‖fiber v x w i‖ = v.step ^ (-(x.κ i : ℤ)) :=
  norm_entry v _ _

public lemma angle_univ : angles v Set.univ = 1 := by
  exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Angular v)))

end TruthMines.Results.TripleProductBasic
