module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Test
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Spectrum

/-!
# Physical vacuum spectral bound from the Wilson torus ratio
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit


variable {I J : Type*} {l : Filter I} [l.NeBot]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A criterion for the physical gap in terms of periodic Wilson integrals.
Time periods and spatial extents vary jointly. The ratio compares two
periods at exactly the same coupling and spatial extents. Its decay is
an assumption along the chosen sequence, which must allow the period to
grow sufficiently fast relative to spatial volume. Existence of a limit
and density of the family represented by the spatial tests are hypotheses. -/
theorem physical_gap_of_periodic_wilson_purity
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (N : ℕ) (S : I → Fin 3 → ℕ) [∀ i j, NeZero (S i j)]
    {β : I → ℝ} (hβ : ∀ i, 0 ≤ β i) (p : I → ℕ) [∀ i, NeZero (p i)]
    (w : I → J → ℕ) (X : ∀ i j, SpatialTest (S i) N (w i j))
    {a : I → ℝ} (ha : ∀ i, 0 < a i) (ha₀ : Tendsto a l (𝓝 0))
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hw : ∀ j, ∃ B : ℝ, ∀ᶠ i in l, a i * w i j ≤ B)
    {m : ℝ} (hm : 0 < m)
    (hd : ∀ᶠ i in l, partitionFunction N (Fin.cons (p i) (S i)) (β i) ^ 2 /
      partitionFunction N (Fin.cons (2*p i) (S i)) (β i) - 1 ≤ Real.exp (-m * (a i * p i)))
    (hD : ∀ j, Tendsto (fun i => (partitionFunction N (Fin.cons (p i) (S i)) (β i) ^ 2 /
      partitionFunction N (Fin.cons (2*p i) (S i)) (β i) - 1) *
        (X i j).fourthMoment (β i) (p i)) l (𝓝 0))
    (hconv : ∀ j (t : ℝ≥0),
      Tendsto (fun i => (X i j).connectedMoment (β i) (p i) ⌊(t : ℝ) / a i⌋₊)
        l (𝓝 (connected U Ω (q j) t)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  refine ThermalTransfer.physical_gap_of_purity U hU₀ hadd hpos Ω hunit hinv q hq
    (fun i => transfer N (S i) (hβ i)) p w (fun i j => (X i j).op (β i))
    ha ha₀ hP hw hm ?_ ?_ ?_ u
  · simpa only [defect_eq] using hd
  · intro j
    apply (hD j).congr'
    have ht : Tendsto (fun i => a i * ((0 : ℕ) : ℝ)) l (𝓝 0) := by simp
    filter_upwards [ThermalTransfer.eventual_room ha hP (hw j) ht] with i hi
    rw [defect_eq, (X i j).fourth_eq (hβ i) hi.1]
  · intro j t
    apply (hconv j t).congr'
    have ht := latticeElapsed_tendsto ha t.property ha₀
    filter_upwards [ThermalTransfer.eventual_room ha hP (hw j) ht] with i hi
    have fit (r s k : ℕ) (h : 2*r+2*k < s) : 2*r+k < s := by omega
    exact ((X i j).covariance_eq (hβ i) (fit _ _ _ hi.2)).symm

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

