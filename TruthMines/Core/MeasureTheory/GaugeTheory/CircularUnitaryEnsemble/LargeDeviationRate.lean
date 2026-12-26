/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationLower

/-! # Equilibrium cost, normalized pressure and the good rate function

The logarithmic energy retains its extended-real singularity. Compact
sublevels and the limiting free energy hold for every continuous field,
without assuming existence of an explicit equilibrium density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def unitaryMinimumCost (V : C(UN 1,ℝ)) : ℝ≥0∞ :=
  ⨅ P : ProbabilityMeasure (UN 1), unitaryCost V P

theorem unitaryMinimumCost_le (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1)) :
    unitaryMinimumCost V≤unitaryCost V P := iInf_le _ _

theorem trueCost_positive_bound (ν : Measure (UN 1)) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (Real.log 3-Real.log 2)≤trueCost ν := by
  unfold trueCost
  have h (p : UN 1 × UN 1) :
      ENNReal.ofReal (Real.log 3-Real.log 2)≤trueCostKernel p := by
    unfold trueCostKernel
    split_ifs
    · exact le_top
    · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (circleLogKernel_le p.1 p.2) _)
  calc
    _ = ∫⁻ _ : UN 1 × UN 1, ENNReal.ofReal (Real.log 3-Real.log 2) ∂ν.prod ν := by simp
    _ ≤ _ := lintegral_mono h

theorem unitaryMinimumCost_pos (V : C(UN 1,ℝ)) : 0<unitaryMinimumCost V := by
  have hp : 0<Real.log 3-Real.log 2 := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  apply (ENNReal.ofReal_pos.mpr hp).trans_le
  apply le_iInf
  intro P
  exact (trueCost_positive_bound P.toMeasure).trans le_self_add

theorem unitaryMinimumCost_ne_top (V : C(UN 1,ℝ)) : unitaryMinimumCost V≠⊤ := by
  let P : ProbabilityMeasure (UN 1) := ⟨unHaar 1,inferInstance⟩
  have hi (u : UN 1) : Integrable (circleLogKernel u) P.toMeasure := integrable_circleLogKernel_haar u
  have hc : Continuous (logPotential P.toMeasure) := by
    have he : logPotential P.toMeasure=(fun _ => (0:ℝ)) := by
      funext u
      exact integral_circleLogKernel_haar u
    rw [he]
    exact continuous_const
  let : NullSingletonClass P.toMeasure := inferInstanceAs (NullSingletonClass (unHaar 1))
  have h := unitaryCost_of_continuous_potential V P hi hc
  exact ne_top_of_le_ne_top (by rw [h]; exact ENNReal.ofReal_ne_top) (unitaryMinimumCost_le V P)

/-- The limiting normalized log partition function. The shifts by log 3
and the norm of V undo the nonnegative cost convention. -/
def unitaryPressure (V : C(UN 1,ℝ)) : ℝ :=
  Real.log 3+‖V‖-(unitaryMinimumCost V).toReal

/-- Hiai–Petz's good rate function, with V = −Q. -/
def unitaryRate (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1)) : ℝ≥0∞ :=
  unitaryCost V P-unitaryMinimumCost V

theorem unitaryRate_closed_sublevel (V : C(UN 1,ℝ)) (r : ℝ≥0∞) :
    IsClosed {P | unitaryRate V P≤r} := by
  have he : {P | unitaryRate V P≤r}={P | unitaryCost V P≤r+unitaryMinimumCost V} := by
    ext P
    change unitaryCost V P-unitaryMinimumCost V≤r ↔ unitaryCost V P≤r+unitaryMinimumCost V
    exact tsub_le_iff_right
  rw [he]
  exact unitaryCost_closed_sublevel V _

theorem unitaryRate_compact_sublevel (V : C(UN 1,ℝ)) (r : ℝ≥0∞) :
    IsCompact {P | unitaryRate V P≤r} := (unitaryRate_closed_sublevel V r).isCompact

theorem unitaryRate_add_minimum (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1)) :
    unitaryRate V P+unitaryMinimumCost V=unitaryCost V P :=
  tsub_add_cancel_of_le (unitaryMinimumCost_le V P)

theorem unitaryRate_iInf (V : C(UN 1,ℝ)) :
    (⨅ P, unitaryRate V P)=0 := by
  have he : (⨅ P, unitaryRate V P)+unitaryMinimumCost V=unitaryMinimumCost V := by
    rw [ENNReal.iInf_add]
    simp_rw [unitaryRate_add_minimum]
    rfl
  exact (ENNReal.add_right_inj (unitaryMinimumCost_ne_top V)).1
    (show unitaryMinimumCost V+(⨅ P, unitaryRate V P)=unitaryMinimumCost V+0 by
      simpa [add_comm] using he)

theorem unitaryRawFreeEnergy_tendsto (V : C(UN 1,ℝ)) :
    Tendsto (fun n : ℕ => rawLogGasFreeEnergy (n+1) V) atTop (𝓝 (unitaryPressure V)) := by
  let C := Real.log 3+‖V‖
  let m := (unitaryMinimumCost V).toReal
  have hfin := unitaryMinimumCost_ne_top V
  have hm : 0<m := (ENNReal.toReal_pos_iff).2 ⟨unitaryMinimumCost_pos V,hfin.lt_top⟩
  have hme : ENNReal.ofReal m=unitaryMinimumCost V := ENNReal.ofReal_toReal hfin
  rw [tendsto_order]
  constructor
  · intro x hx
    change x<C-m at hx
    let a := (m+(C-x))/2
    have ha : 0<a := by dsimp [a]; linarith
    have ham : m<a := by dsimp [a]; linarith
    have hlt : unitaryMinimumCost V < ENNReal.ofReal a := by
      rw [← hme]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).2 ham
    obtain ⟨P,hP⟩ := iInf_lt_iff.mp hlt
    filter_upwards [eventually_restrictedRawPartition_lower V isOpen_univ P (mem_univ P) hP]
      with n hn
    rw [restrictedRawPartition_univ] at hn
    have hh := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at hh
    have hN : (0:ℝ)<(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    have hfree : C-a≤rawLogGasFreeEnergy (n+1) V := by
      apply (le_div_iff₀ (sq_pos_of_pos hN)).2
      simpa only [mul_comm (C-a)] using hh
    change x<rawLogGasFreeEnergy (n+1) V
    dsimp [a] at hfree
    linarith
  · intro x hx
    change C-m<x at hx
    let a := (m+max 0 (C-x))/2
    let b := (a+(C-x))/2
    have ham : a<m := by
      dsimp [a]
      have h : max 0 (C-x)<m := max_lt hm (by linarith)
      linarith
    have hapos : 0<a := by dsimp [a]; linarith [le_max_left (0:ℝ) (C-x)]
    have hab : b<a := by
      dsimp [b,a]
      linarith [le_max_right (0:ℝ) (C-x)]
    have hcost (P : ProbabilityMeasure (UN 1)) (_ : P∈Set.univ) :
        ENNReal.ofReal a<unitaryCost V P := by
      apply lt_of_lt_of_le _ (unitaryMinimumCost_le V P)
      rw [← hme]
      exact (ENNReal.ofReal_lt_ofReal_iff hm).2 ham
    filter_upwards [eventually_restrictedRawPartition_upper V isClosed_univ hcost hab] with n hn
    rw [restrictedRawPartition_univ] at hn
    have hh := Real.log_le_log (rawLogGasPartition_pos (n+1) V.continuous) hn
    rw [Real.log_exp] at hh
    have hN : (0:ℝ)<(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    have hfree : rawLogGasFreeEnergy (n+1) V≤C-b := by
      apply (div_le_iff₀ (sq_pos_of_pos hN)).2
      simpa only [mul_comm (C-b)] using hh
    change rawLogGasFreeEnergy (n+1) V<x
    dsimp [b,a] at hfree
    linarith [le_max_right (0:ℝ) (C-x)]

theorem unitaryPressure_tendsto (V : C(UN 1,ℝ)) :
    Tendsto (fun N : ℕ => logGasFreeEnergy N V) atTop (𝓝 (unitaryPressure V)) := by
  have ht : Tendsto (fun N : ℕ => rawLogGasFreeEnergy N V) atTop (𝓝 (unitaryPressure V)) :=
    (tendsto_add_atTop_iff_nat 1).1 (unitaryRawFreeEnergy_tendsto V)
  simp_rw [logGasFreeEnergy_eq _ V.continuous]
  simpa using ht.sub log_factorial_div_square_tendsto

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
