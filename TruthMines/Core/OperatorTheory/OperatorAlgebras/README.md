# Operator algebras

Classical von Neumann algebra theory for the `operator-algebras-ktheory` track, built on Mathlib's
`VonNeumannAlgebra`, `StarSubalgebra`, `PointwiseConvergenceCLM` (strong operator topology) and
`ContinuousLinearMapWOT` (weak operator topology).

| Module | Main results |
| --- | --- |
| [Bicommutant.lean](Bicommutant.lean) | Von Neumann density theorem (`exists_mem_forall_norm_sub_lt`); the strong and the weak closure of a unital star-subalgebra equal its bicommutant (`closure_strong_eq_bicommutant`, `closure_weak_eq_bicommutant`); equivalence of the three definitions of a von Neumann algebra (`bicommutant_eq_self_tfae`), and the same statement for Mathlib's bundled `VonNeumannAlgebra` (`vonNeumannOfIsClosed`, `isClosed_weak_vonNeumannAlgebra`) |
| [RegularRepresentation.lean](RegularRepresentation.lean) | Left and right translations of a discrete group on `ℓ²(Γ)`, exchanged by the Core conjugation `conjIsometry`; matrix coefficients, and the commutation of the two commutants (`commute_of_mem_centralizers`) |
| [GroupVonNeumann.lean](GroupVonNeumann.lean) | `L(Γ)` (`groupVonNeumann`), the commutation theorem `L(Γ)' = R(Γ)` (`commutant_groupVonNeumann`), and `L(Γ)` as the weak closure of the span of the left translations (`weak_closure_span_leftTranslation`) |
| [GroupTrace.lean](GroupTrace.lean) | The canonical trace: trace property, positivity and faithfulness on `L(Γ)` |
| [GroupFactor.lean](GroupFactor.lean) | `L(Γ)` has trivial center if and only if every nontrivial conjugacy class is infinite (`groupVonNeumann_center_trivial_iff`) |

C*-algebra representation theory (states, GNS theorem, universal GNS representation, pure states,
completely positive maps, Stinespring dilation, and Kadison–Schwarz) lives in
[CStarGNS/README.md](CStarGNS/README.md).

The group results hold for every discrete group, with no countability assumption. The compact-group
analogue on Haar `L²` is in
[CompactGroupVonNeumann.lean](../../MeasureTheory/GaugeTheory/CompactGroupVonNeumann.lean).

Not covered here: Kaplansky density, preduals and normality, and Murray–von Neumann dimension.
