module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson

/-!
# Exact medium-coupling regression certificates

Only rational closed expressions are reduced here. The containment of the
real Wilson coefficient is supplied by the general theorem, not by a
floating-point computation or an unverified numerical special-function oracle.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open Set

theorem wilsonNormalizedCoeff_halfSpin_twoPointFour :
    wilsonNormalizedCoeff 1 (12/5 : ℝ) ∈
      Icc ((4935127840 : ℝ) / 10000000000) ((4935127841 : ℝ) / 10000000000) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (12/5 : ℚ))
    (y := (12/5 : ℚ)) (l := (4935127840/10000000000 : ℚ))
    (u := (4935127841/10000000000 : ℚ)) (by norm_num) 10 1
    (β := ((12/5 : ℚ) : ℝ)) (by exact ⟨le_rfl, le_rfl⟩)
    (by decide +kernel)
    (by decide +kernel)
  simpa using h

theorem wilsonNormalizedCoeff_oneSpin_twoPointFour :
    wilsonNormalizedCoeff 2 (12/5 : ℝ) ∈
      Icc ((1774786932 : ℝ) / 10000000000) ((1774786933 : ℝ) / 10000000000) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (12/5 : ℚ))
    (y := (12/5 : ℚ)) (l := (1774786932/10000000000 : ℚ))
    (u := (1774786933/10000000000 : ℚ)) (by norm_num) 10 2
    (β := ((12/5 : ℚ) : ℝ)) (by exact ⟨le_rfl, le_rfl⟩)
    (by decide +kernel)
    (by decide +kernel)
  simpa using h

theorem wilsonNormalizedCoeff_twoSpin_twoPointFour :
    wilsonNormalizedCoeff 4 (12/5 : ℝ) ∈
      Icc ((114251897 : ℝ) / 10000000000) ((114251898 : ℝ) / 10000000000) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (12/5 : ℚ))
    (y := (12/5 : ℚ)) (l := (114251897/10000000000 : ℚ))
    (u := (114251898/10000000000 : ℚ)) (by norm_num) 10 4
    (β := ((12/5 : ℚ) : ℝ)) (by exact ⟨le_rfl, le_rfl⟩)
    (by decide +kernel)
    (by decide +kernel)
  simpa using h

theorem wilsonNormalizedCoeff_halfSpin_uncertainCoupling {β : ℝ}
    (hβ : β ∈ Icc (2399/1000 : ℝ) (2401/1000 : ℝ)) :
    wilsonNormalizedCoeff 1 β ∈ Icc (4933/10000 : ℝ) (4937/10000 : ℝ) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (2399/1000 : ℚ))
    (y := (2401/1000 : ℚ)) (l := (4933/10000 : ℚ)) (u := (4937/10000 : ℚ))
    (by norm_num) 10 1 (β := β) (by simpa using hβ)
    (by decide +kernel)
    (by decide +kernel)
  simpa using h


theorem wilsonNormalizedCoeff_halfSpin_zero_coupling : wilsonNormalizedCoeff 1 0 = 0 :=
  wilsonNormalizedCoeff_beta_zero (by norm_num)

theorem wilsonNormalizedCoeff_halfSpin_interval_from_zero {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) (1/2 : ℝ)) :
    wilsonNormalizedCoeff 1 β ∈ Icc (0 : ℝ) (1/8 : ℝ) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := 0) (y := (1/2 : ℚ))
    (l := 0) (u := (1/8 : ℚ)) (by norm_num) 4 1
    (β := β) (by simpa using hβ)
    (by decide +kernel)
    (by decide +kernel)
  simpa using h


/-- A larger exact regression: spin six, depth eighteen, at the same coupling.
The interval has width one unit in its 22nd decimal place. -/
theorem wilsonNormalizedCoeff_sixSpin_twoPointFour :
    wilsonNormalizedCoeff 12 (12/5 : ℝ) ∈
      Icc ((8283633801279 : ℝ) / 10000000000000000000000)
        ((8283633801280 : ℝ) / 10000000000000000000000) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (12/5 : ℚ))
    (y := (12/5 : ℚ)) (l := (8283633801279/10000000000000000000000 : ℚ))
    (u := (8283633801280/10000000000000000000000 : ℚ)) (by norm_num) 18 12
    (β := ((12/5 : ℚ) : ℝ)) (by exact ⟨le_rfl, le_rfl⟩)
    (by decide +kernel) (by decide +kernel)
  simpa using h

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
