module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Data

/-!
# The periodic Wilson transfer as a thermal system
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β)

/-- The same physical transfer works at every positive time period. -/
theorem exists_transfer (hβ : 0 ≤ β) :
    ∃ T : ThermalTransfer (gaugeFixed (S := S) (N := N)),
      T.op = spatialPhysicalWilsonTransfer (S := S) (N := N) β ∧
      ∀ (p : ℕ) [NeZero p], T.Z p = partitionFunction N (Fin.cons p S) β := by
  obtain ⟨ι, e, v, hv, he, htr⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have ht : ∃ i, 0 < v i := by
    by_contra! h
    have heq : (fun i => (v i)^1) = fun _ => (0 : ℝ) := by
      funext i
      exact (pow_one _).trans (le_antisymm (h i) (hv i))
    have h₁ := htr 1
    rw [heq] at h₁
    exact (partitionFunction_pos N (Fin.cons 1 S) β).ne' (h₁.unique hasSum_zero)
  refine ⟨⟨ι, e, spatialPhysicalWilsonTransfer β, spatialPhysicalWilsonTransfer_positive hβ,
    v, hv, he, ht, ?_⟩, rfl, fun p _ => (htr p).tsum_eq⟩
  intro p hp
  let : NeZero p := ⟨hp.ne'⟩
  exact (htr p).summable

/-- Thermal traces of the physical four-dimensional Wilson transfer. -/
def transfer (hβ : 0 ≤ β) : ThermalTransfer (gaugeFixed (S := S) (N := N)) :=
  (exists_transfer N S hβ).choose

theorem op_eq : (transfer N S hβ).op = spatialPhysicalWilsonTransfer β :=
  (exists_transfer N S hβ).choose_spec.1

theorem Z_eq (p : ℕ) [NeZero p] :
    (transfer N S hβ).Z p = partitionFunction N (Fin.cons p S) β :=
  (exists_transfer N S hβ).choose_spec.2 p

/-- Ratio of ordinary torus partition functions at unchanged spatial volume. -/
theorem defect_eq (p : ℕ) [NeZero p] :
    (transfer N S hβ).defect p = partitionFunction N (Fin.cons p S) β ^ 2 /
      partitionFunction N (Fin.cons (2*p) S) β - 1 := by
  rw [ThermalTransfer.defect, Z_eq, Z_eq]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

