# Extensive thermal pressure lower bound with vanishing weak-coupling exponent

[Theorem.lean](Theorem.lean) proves `thermal_pressure` (claimed as
`Claim.thermal_pressure` in [Statement.lean](Statement.lean) and exported by
[Solution.lean](Solution.lean)) for the four-dimensional isotropic `SU(2)`
Wilson lattice gauge theory on periodic tori.

## Statement

For spatial side `L` and temporal period `t`, define the partition-function
doubling logarithm ([Statement.lean](Statement.lean), originally in
[Gap.lean](Gap.lean)):

```
doublingLog β L t = log (Z(t, L, β)² / Z(2t, L, β))
```

where `Z(t, L, β) = partitionFunction 2 (slabShape t L) β`. The predicate
`Extensive β E` asserts `E > 0` together with constants `c > 0` and `n : ℕ`
such that for all `L ≥ n` and `t ≥ n` (independently),

```
c * L³ * exp(-t * E) ≤ doublingLog β L t.
```

`thermal_pressure` constructs `E : ℝ → ℝ` with `E(β) → 0` as `β → ∞`,
eventually equal to `K * Mesoscopic.inverseScale β` for some `K > 0`
(where `Mesoscopic.inverseScale β = (log β / β^(1/48))^(2/15)` from
[YangMills4DPlaquetteCorrelationLength/Statement/Periodic.lean](../YangMills4DPlaquetteCorrelationLength/Statement/Periodic.lean)),
such that `Extensive β (E β)` holds for every `β > 0`.

## Proof structure

1. [BandFloor.lean](BandFloor.lean), [Smoothing.lean](Smoothing.lean),
   [Purification.lean](Purification.lean), [Entropy.lean](Entropy.lean),
   [Regular.lean](Regular.lean), [Forward.lean](Forward.lean),
   [Prediction.lean](Prediction.lean), [Measurement.lean](Measurement.lean),
   [Step.lean](Step.lean), [Transfer.lean](Transfer.lean),
   [ThermalLink.lean](ThermalLink.lean), [Geometry.lean](Geometry.lean),
   [Data.lean](Data.lean), and [Pressure.lean](Pressure.lean) establish the
   finite-volume band-pressure bound (`band_pressure`).
2. [Approximation.lean](Approximation.lean), [Anchor.lean](Anchor.lean),
   [Rotation.lean](Rotation.lean), and [Compactness.lean](Compactness.lean)
   pass from finite-volume partition function tests to even-time periodic
   infinite-volume limits.
3. [Gap.lean](Gap.lean) proves `pressure_gap` and `lowerTail_of_rate`, relating
   `LowerTail` to the plaquette spectral measure.
4. [Theorem.lean](Theorem.lean) combines `pressure_gap` with
   `Mesoscopic.nonstationary_rate` from
   [YangMills4DPlaquetteCorrelationLength](../YangMills4DPlaquetteCorrelationLength/Mesoscopic/Decay.lean)
   to derive `weak_tail` and `thermal_pressure`.
