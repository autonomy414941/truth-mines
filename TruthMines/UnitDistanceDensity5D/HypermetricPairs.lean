import TruthMines.UnitDistanceDensity5D.HypermetricGrid

/-!
# Kernel computation of the two-radius checks

Each stripe checks one row against the upper triangle of the grid. Splitting the proof
into ranges of radii keeps the kernel's reduction caches bounded.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

def stripe (i : ℕ) := (List.range 61).all fun j => decide (j < i) || check i j

set_option maxHeartbeats 0
set_option maxRecDepth 8000

private theorem radii_0_to_11 (i : ℕ) (hl : 0 ≤ i) (hh : i < 12) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_12_to_17 (i : ℕ) (hl : 12 ≤ i) (hh : i < 18) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_18_to_22 (i : ℕ) (hl : 18 ≤ i) (hh : i < 23) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_23_to_26 (i : ℕ) (hl : 23 ≤ i) (hh : i < 27) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_27_to_30 (i : ℕ) (hl : 27 ≤ i) (hh : i < 31) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_31_to_34 (i : ℕ) (hl : 31 ≤ i) (hh : i < 35) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_35_to_38 (i : ℕ) (hl : 35 ≤ i) (hh : i < 39) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_39_to_42 (i : ℕ) (hl : 39 ≤ i) (hh : i < 43) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_43_to_46 (i : ℕ) (hl : 43 ≤ i) (hh : i < 47) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_47_to_50 (i : ℕ) (hl : 47 ≤ i) (hh : i < 51) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_51_to_55 (i : ℕ) (hl : 51 ≤ i) (hh : i < 56) : stripe i = true := by
  interval_cases i <;> decide +kernel

private theorem radii_56_to_60 (i : ℕ) (hl : 56 ≤ i) (hh : i < 61) : stripe i = true := by
  interval_cases i <;> decide +kernel

theorem pairs (i : ℕ) (hi : i ≤ 60) : stripe i = true := by
  by_cases h12 : i < 12
  · exact radii_0_to_11 i (by omega) h12
  by_cases h18 : i < 18
  · exact radii_12_to_17 i (by omega) h18
  by_cases h23 : i < 23
  · exact radii_18_to_22 i (by omega) h23
  by_cases h27 : i < 27
  · exact radii_23_to_26 i (by omega) h27
  by_cases h31 : i < 31
  · exact radii_27_to_30 i (by omega) h31
  by_cases h35 : i < 35
  · exact radii_31_to_34 i (by omega) h35
  by_cases h39 : i < 39
  · exact radii_35_to_38 i (by omega) h39
  by_cases h43 : i < 43
  · exact radii_39_to_42 i (by omega) h43
  by_cases h47 : i < 47
  · exact radii_43_to_46 i (by omega) h47
  by_cases h51 : i < 51
  · exact radii_47_to_50 i (by omega) h51
  by_cases h56 : i < 56
  · exact radii_51_to_55 i (by omega) h56
  by_cases h61 : i < 61
  · exact radii_56_to_60 i (by omega) h61
  omega

end TruthMines.UnitDistanceDensity5D.Hypermetric
