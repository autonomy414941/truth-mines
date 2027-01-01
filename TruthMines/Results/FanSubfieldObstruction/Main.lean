module

public import TruthMines.Results.FanSubfieldObstruction.SubfieldArcKernel
public import TruthMines.Results.FanSubfieldObstruction.Char3MatchingCollapse
public import TruthMines.Results.FanSubfieldObstruction.GlynnFanRefutation
public import TruthMines.Results.FanSubfieldObstruction.FiveSetDescent
public import TruthMines.Results.FanSubfieldObstruction.PairCoordinates
public import TruthMines.Results.FanSubfieldObstruction.GlynnAdmissibility
public import TruthMines.Results.FanSubfieldObstruction.GlynnHeightExclusion
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightClassification
public import TruthMines.Results.FanSubfieldObstruction.NrcRationalApolar
public import TruthMines.Results.FanSubfieldObstruction.NrcLineTransport
public import TruthMines.Results.FanSubfieldObstruction.NrcChartReduction
public import TruthMines.Results.FanSubfieldObstruction.NrcFullHeightRigidity
public import TruthMines.Results.FanSubfieldObstruction.ProjectionVacuity

/-!
# Subfield-Arc Obstructions, Characteristic-3 Matching Collapse, and Refutation of `D_3^{(2)}(9)` Rigidity

Root entry point for the `TruthMines.FanSubfieldObstruction` package.

Headline results:
- `ladder_arc_chowdhury_kernel` and `deficient_oval_rigidity_iff_classification`
  (`ProjectionVacuity.lean`): when `q = 3e + 3`, every `F_q`-rational arc of size
  `r + 2e + 3` in `PG(r + 1, q)` has a nowhere-zero kernel at lift `e`. These are all the
  projections of a hypothetical `(q + 2)`-arc. Kernel rigidity for `(q + 1)`-arcs is
  therefore equivalent to their bare classification, and
  `no_long_arc_of_oval_classification` derives the MDS case from that classification
  without using the kernel.
- `NrcSecant.no_subfield_normalLift_arc` excludes all base-field 11-arc lifts
  of the `GF(9)` rational normal quartic 10-arc over every extension field,
  `NrcSecant.fullNormalHeightRigidity_iff_admissible_lines` reduces `GF(81)`
  height rigidity strictly to admissible `GF(9)`-rational chart lines,
  `NrcSecant.unique_admissible_infinity_pivot` and
  `NrcSecant.fullNormalHeightRigidity_iff_three_pivot_lines` settle the unique
  `pivot = 9` line and reduce all remaining `21,585` lines to the three-pivot
  chart (`pivot ∈ {6, 7, 8}`), and `NrcSecant.NormalLineTransport.pullback_rigidity`
  transports height rigidity across `PGL(2, 9)` monomial orbit edges over every
  extension field.
- `NrcSecant.rational_tangents_classification` proves parent Chowdhury rigidity
  (`462/462`) and Hankel rank two across all ten rational-tangent lines (the
  36-triple vanishing star stratum, `NrcSecant.tangent_infinity_star_vanishes`)
  over every extension of `GF(9)`, and `NrcSecant.rational_apolar_height_rigidity`
  unifies it with `NrcSecant.conjugate_secants_classification` while excluding all
  45 split base-field apolar quadratics (`NrcSecant.two_rational_syndromes_excluded`).
- `NrcSecant.normalLift_nrc_iff_hankel_rank_one` identifies all NRC lifts of the
  full normal 10-arc. `NrcSecant.conjugate_secants_classification` proves the
  parent rank-drop criterion on every conjugate secant in every extension.
- `glynn_lift_exclusion` proves that every arc lift of the full Glynn 10-arc to
  `PG(5,81)` has trivial degree-two Chowdhury left kernel.
- `universal_subfield_arc_chowdhury_kernel` (`subfield_arc_chowdhury_kernel` in
  `SubfieldArcKernel.lean`):
  over any field homomorphism `φ : F →+* K` from an odd finite field `F` of cardinality `q`, every
  `m`-arc `v` in `PG(r + 1, F)` and every positive even integer `a` with
  `a * (m - r - 1) = (a - 1) * q + 1 + e` yields an all-nonzero left-kernel vector
  `y C = ((∏ u ∉ C, detRow (φ ∘ v) u C)⁻¹) ^ a` in `InChowdhuryLeftKernel (φ ∘ v) e y`.
- `universal_nrc_field_extension_descent` (`liesOnNRC_map_iff` in `SubfieldArcKernel.lean`):
  for any field homomorphism `φ : F →+* K` and any `m`-arc `v` in `PG(k - 1, F)` (`k ≥ 2`,
  `m ≥ k + 2`), `φ ∘ v` lies on a normal rational curve over `K` if and only if `v` lies on a
  normal rational curve over `F`.
- `universal_char_3_matching_collapse` (`char_3_matching_collapse` in
  `Char3MatchingCollapse.lean`):
  over any field `K` of characteristic `3`, for any `n ≥ 1`, any `(2n + 1)`-set `Y`, and any
  boundary-kernel function `f` on `Y`, all `n`-matchings in `Y` have equal `matchingSum` up to
  sign (`±1`).
- `char_3_coboundary_obstruction_on_7_points` (`fiveSetWeight_coboundary2_eq_zero` and
  `const_one_in_matching_kernel_and_not_coboundary` in `Char3MatchingCollapse.lean`):
  for every 5-subset `A` over a field of characteristic `3`, `fiveSetWeight A` vanishes on every
  2-coboundary `coboundary2 g`, while on the constant `1` function (which lies in the kernel of
  all 3-matchings) `fiveSetWeight A 1 = 1 ≠ 0`.
- `refutation_of_fan_D32_rigidity` (`glynn_refutes_fan_D32_rigidity` and
  `glynn_refutes_fan_D32_rigidity_galoisField` in `GlynnFanRefutation.lean`):
  unconditional refutation of `D_3^{(2)}(9)` rigidity over EVERY characteristic-3 field containing
  `√(-1)`, and in particular over `GaloisField 3 (2 * m)` for every `m ≥ 1` (including `GF(9)` and
  `GF(81)`): the projected Glynn 9-arc is a non-NRC 9-arc in `PG(3)` carrying an all-nonzero vector
  simultaneously in `InChowdhuryLeftKernel v 2 y` and `InFanKernelD v 2 y` with nonzero
  `fiveSetWeight` (not a 2-coboundary).
- `not_fiveSetDescent_of_11_nodes` refutes simultaneous projected five-set
  vanishing over every characteristic-three field with 11 distinct elements.
- `nonzero_kernel_iff_compatible_pair_data` characterizes the parent kernel by
  zero-degree graphs for the determinant pairs that recover the same row values.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open TruthMines.ArcMatrixKernelRigidity

/-- Headline entry point: universal subfield-arc left kernel of Chowdhury's matrix `M_{φ ∘ v}^{↑e}`
for every odd finite field `F`, every `φ : F →+* K`, and every even `a ≥ 2`. -/
theorem universal_subfield_arc_chowdhury_kernel {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K]
    {r m e a : ℕ} (hodd : Odd (Fintype.card F)) (ha2 : 2 ≤ a) (ha_even : Even a)
    (hm : r + 2 ≤ m) (heq : a * (m - r - 1) = (a - 1) * Fintype.card F + 1 + e)
    (φ : F →+* K) {v : Fin m → Fin (r + 2) → F} (hv : IsArc v) :
    InChowdhuryLeftKernel (fun i j => φ (v i j)) e
      (fun C => ((∏ u ∈ Finset.univ \ C, detRow (fun i j => φ (v i j)) u C)⁻¹) ^ a) :=
  (subfield_arc_chowdhury_kernel hodd φ hm ha2 ha_even heq hv).2

/-- Headline entry point: universal field-extension descent of `LiesOnNRC`. -/
theorem universal_nrc_field_extension_descent {F K : Type*} [Field F] [Field K]
    {m k : ℕ} (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
    (φ : F →+* K) {v : Fin m → Fin k → F} (hv : IsArc v) :
    LiesOnNRC (fun i j => φ (v i j)) ↔ LiesOnNRC v :=
  liesOnNRC_map_iff hk hkm φ hv

/-- Headline entry point: universal characteristic-3 matching collapse on `(2n + 1)`-sets. -/
theorem universal_char_3_matching_collapse {α K : Type*} [DecidableEq α] [Field K]
    [CharP K 3] {n : ℕ} {Y : Finset α}
    (hY : Y.card = 2 * n + 1) {f : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n - 1 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {p p' : Fin n → α × α} (hp : IsMatchingIn Y p) (hp' : IsMatchingIn Y p') :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ matchingSum f p' = (s : K) * matchingSum f p :=
  char_3_matching_collapse hY hbdry hp hp'

/-- Headline entry point: exact 7-point characteristic-3 coboundary obstruction via `fiveSetWeight`. -/
theorem char_3_coboundary_obstruction_on_7_points {α K : Type*} [DecidableEq α] [Field K]
    [CharP K 3] {Y A : Finset α} (hA : A.card = 5) :
    (∀ g : Finset α → K, fiveSetWeight A (coboundary2 g) = 0) ∧
    (∀ p : Fin 3 → α × α, IsMatchingIn Y p → matchingSum (fun _ => (1 : K)) p = 0) ∧
    fiveSetWeight A (fun _ => (1 : K)) = 1 ∧
    ¬ ∃ g : Finset α → K, ∀ T ∈ A.powersetCard 3, coboundary2 g T = (1 : K) :=
  ⟨fiveSetWeight_coboundary2_eq_zero hA, const_one_in_matching_kernel_and_not_coboundary hA⟩

/-- Headline entry point: unconditional refutation of Fan's `D_3^{(2)}(9)` rigidity over every
characteristic-3 field containing `√(-1)` (including `GaloisField 3 (2 * m)` for every `m ≥ 1`). -/
theorem refutation_of_fan_D32_rigidity {K : Type*} [Field K] [CharP K 3]
    (hsqrt : ∃ i : K, i ^ 2 + 1 = 0) :
    ∃ (v : Fin 9 → Fin 4 → K) (y : Finset (Fin 9) → K),
      IsArc v ∧
      ¬ LiesOnNRC v ∧
      (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y ∧
      ∃ (U A : Finset (Fin 9)), U.card = 2 ∧ A.card = 5 ∧ Disjoint A U ∧
        fiveSetWeight A (fun C => y C * ∏ u ∈ U, detRow v u C) ≠ 0 ∧
        ¬ ∃ g : Finset (Fin 9) → K,
          ∀ T ∈ A.powersetCard 3, coboundary2 g T = y T * ∏ u ∈ U, detRow v u T :=
  glynn_refutes_fan_D32_rigidity hsqrt

/-- Headline entry point: unconditional refutation of Fan's `D_3^{(2)}(9)` rigidity over
`GaloisField 3 (2 * m)` for every `m ≥ 1` (e.g. `GF(9)` at `m = 1`, `GF(81)` at `m = 2`). -/
theorem refutation_of_fan_D32_rigidity_galoisField (m : ℕ) (hm : 0 < m) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (v : Fin 9 → Fin 4 → GaloisField 3 (2 * m))
      (y : Finset (Fin 9) → GaloisField 3 (2 * m)),
      IsArc v ∧
      ¬ LiesOnNRC v ∧
      (∀ C : Finset (Fin 9), C.card = 3 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y ∧
      ∃ (U A : Finset (Fin 9)), U.card = 2 ∧ A.card = 5 ∧ Disjoint A U ∧
        fiveSetWeight A (fun C => y C * ∏ u ∈ U, detRow v u C) ≠ 0 ∧
        ¬ ∃ g : Finset (Fin 9) → GaloisField 3 (2 * m),
          ∀ T ∈ A.powersetCard 3, coboundary2 g T = y T * ∏ u ∈ U, detRow v u T :=
  glynn_refutes_fan_D32_rigidity_galoisField m hm

/-- Headline entry point: complete parent height rigidity across all `1,554,192`
projective `GF(81)` height classes in the `GF(9)`-subfield projection family over the
10-point `GF(9)` rational normal quartic (one point above Fan's unconditional 10-point
rank range at `p = 3, k = 6, e = 2`, `arXiv:2610.03740v2` §4.4). -/
theorem full_normal_lift_height_rigidity : NrcSecant.FullNormalHeightRigidity.Statement :=
  NrcSecant.full_normal_height_rigidity

/-- Headline entry point: restricted `H4*(6)` across all `GF(81)` 11-arc lifts in the
`GF(9)`-subfield projection family over the 10-point `GF(9)` rational normal quartic
(arbitrary 11-arcs in `PG(5, 81)` and the dimension-30 MDS conjecture over `GF(81)`
remain open). -/
theorem full_normal_lift_h4_star_6 : NrcSecant.FullNormalH4.Statement :=
  NrcSecant.full_normal_h4

end TruthMines.FanSubfieldObstruction
