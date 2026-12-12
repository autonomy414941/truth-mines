import TruthMines.Frontier
import TruthMines.AndrewsCurtisConjecture.KernelReplayAndLengthFourteenFrontier

/-!
# Settled Frontier Theorems and Open Conjectures for the Andrews-Curtis Conjecture

This module registers the pure-kernel settled results and open frontier targets for the
**Andrews-Curtis Conjecture** (Andrews & Curtis, *Amer. Math. Monthly* 72, 1965) and the
**Akbulut-Kirby / Higman-Neumann / Miller-Schupp / Wada-MMS** benchmark hierarchies:

* `AndrewsCurtisStructuralInvariantsAndDestabilizationElimination` (settled): derived six-stage
  relator swap from `AC1`–`AC3`, abelianization `GL_r(ℤ)` unimodularity barrier under
  `StableACEquiv`, Church-Rosser destabilization elimination for `StableACEquiv` and
  `StablyACTrivial`, and two-to-three generator graph-stabilization equivalence without an extra
  Tietze substitution axiom.
* `AkbulutKirbyBaseCasesAndUniversalQuotientCollapse` (settled): pure-kernel unstabilized
  `ACTrivial` certificates for `AK(n)` across `n ≤ 2`, unconditional `PresentsTrivialGroup` for
  `AK(n)` across all `n : ℕ` and `Higman₂(n, k)` across all `n, k ≥ 1`, and universal quotient /
  representation-variety collapse (`Hom_rel(AK(n), H) = {1}`) for every target group `H`.
* `DirectLengthFourteenMillerSchuppEquivalencesAndWadaMeridians` (settled): direct un-automorphised
  `ACEquiv` equivalences `AK(3) ~_{AC} MS(3, y x² y)`, `AK(3) ~_{AC} MS(3, y⁻¹ x² y⁻¹)`,
  `Higman₂(2, 2) ~_{AC} MS(2, y x² y⁻¹ x⁻²)`, and
  `MS(2, y x² y x⁻²) ~_{AC} MS(2, x⁻² y⁻¹ x² y⁻¹)` (strengthening Carreras 2026
  `arXiv:2607.23611` Theorems 3–4 by eliminating outer `Aut(F_2)` automorphisms), unconditional
  `PresentsTrivialGroup` across all six length-14 Miller-Schupp benchmarks, unconditional
  `ACTrivial` of `P_MMS(w)` for all three Wada meridian generators `w ∈ {x, y, z}`, and the exact
  1-stabilized and multi-stabilized equivalence between `P_MMS(x⁻¹ y z)` and the length-25
  Shehper-Lisitsa presentation (`arXiv:2408.15332`, `arXiv:2501.18601`).
* `AndrewsCurtisAkbulutKirbyThreeTrivialization` (open): `ACTrivial (akbulutKirbyPresentation 3)`,
  the unique minimal length-13 two-generator potential counterexample (`AK(3)`).
* `AndrewsCurtisAkbulutKirbyFamilyConjecture` (open): `∀ n : ℕ, ACTrivial (akbulutKirbyPresentation n)`
  (Akbulut & Kirby, *Topology* 24, 1985; open for `n ≥ 3`).
* `GlobalUnstabilizedAndrewsCurtisConjecture` (open): every balanced presentation presenting the
  trivial group is unstabilized `ACTrivial`.
* `GlobalStableAndrewsCurtisConjecture` (open): every balanced presentation presenting the trivial
  group is `StablyACTrivial`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Settled Results -/

/-- **Settled Theorem A (Derived Swap, Abelianization Barrier, Destabilization Elimination, and
Graph-Stabilization Equivalence)**:
from the three minimal elementary moves (`invert`, `mulRight`, `conjGen`), relator permutation is
derivable without an extra axiom, `|(exponentMatrix P).det| = 1` holds for every `StablyACTrivial`
balanced presentation, every `StableACEquiv` and `StablyACTrivial` witness normalizes to pure
forward `StabChain` stabilizations without destabilization moves, and three-generator graph
presentations `⟨x, y, z | RA, RB, z⁻¹ E(x, y)⟩` satisfy exact 1-stabilized and multi-stabilized
equivalences with `⟨x, y | RA(x, y, E), RB(x, y, E)⟩`. -/
@[open_question, search_keys "Andrews-Curtis conjecture" "stabilized Andrews-Curtis"
  "destabilization elimination" "abelianization exponent matrix"]
def AndrewsCurtisStructuralInvariantsAndDestabilizationElimination : Prop :=
  (∀ {r : ℕ} (P : BalancedPresentation r) {i j : Fin r}, i ≠ j →
    ACEquiv P (updateRelator (updateRelator P i (P j)) j (P i))) ∧
  (∀ {r : ℕ} {P : BalancedPresentation r}, StablyACTrivial P →
    |(exponentMatrix P).det| = 1) ∧
  (∀ {r : ℕ} (P : BalancedPresentation r),
    StablyACTrivial P ↔
      ∃ (m : ℕ) (P' : BalancedPresentation m), StabChain P P' ∧ ACTrivial P') ∧
  (∀ (RA RB : FreeGroup (Fin 3)) (E : FreeGroup (Fin 2)),
    let z : FreeGroup (Fin 3) := FreeGroup.of (Fin.last 2)
    let E' : FreeGroup (Fin 3) := FreeGroup.map Fin.castSucc E
    let Q : BalancedPresentation 3 := Fin.lastCases (z⁻¹ * E') ![RA, RB]
    let Pelim : BalancedPresentation 2 := ![substLastHom E RA, substLastHom E RB]
    (ACTrivial Q ↔ ACTrivial (stabilizePresentation Pelim)) ∧
      (StablyACTrivial Q ↔ StablyACTrivial Pelim))

theorem andrewsCurtisStructuralInvariantsAndDestabilizationElimination_proved :
    AndrewsCurtisStructuralInvariantsAndDestabilizationElimination :=
  ⟨@acEquiv_swap,
   @abs_det_exponentMatrix_eq_one_of_stablyACTrivial,
   stablyACTrivial_iff_exists_stabChain_acTrivial,
   acTrivial_threeGen_graph_stabilization_iff⟩

/-- **Settled Theorem B (Akbulut-Kirby Base Cases `n ≤ 2` and All-Parameter Universal Quotient
Collapse Barrier)**:
`akbulutKirbyPresentation n` is unstabilized `ACTrivial` for all `n ≤ 2`, unconditionally presents
the trivial group for every `n : ℕ` (alongside `higmanTwoGenPresentation n k` for all `n, k ≥ 1`),
and has singleton relator-vanishing homomorphism set `Hom_rel(AK(n), H) = {1}` into every target
group `H`. -/
@[open_question, search_keys "Akbulut-Kirby presentation" "AK(2)" "Higman presentation"
  "quotient collapse barrier"]
def AkbulutKirbyBaseCasesAndUniversalQuotientCollapse : Prop :=
  (∀ {n : ℕ}, n ≤ 2 → ACTrivial (akbulutKirbyPresentation n)) ∧
  (∀ n : ℕ, PresentsTrivialGroup (akbulutKirbyPresentation n)) ∧
  (∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → PresentsTrivialGroup (higmanTwoGenPresentation n k)) ∧
  (∀ (n : ℕ) (H : Type) [Group H],
    {φ : FreeGroup (Fin 2) →* H | ∀ i : Fin 2, φ (akbulutKirbyPresentation n i) = 1} =
      {(1 : FreeGroup (Fin 2) →* H)})

theorem akbulutKirbyBaseCasesAndUniversalQuotientCollapse_proved :
    AkbulutKirbyBaseCasesAndUniversalQuotientCollapse :=
  ⟨fun hn => akbulutKirby_le_two_acTrivial hn,
   akbulutKirby_presents_trivial_group,
   fun hn hk => higmanTwoGen_presents_trivial_group hn hk,
   fun n H _ => (akbulutKirby_quotient_collapse_barrier n H).1⟩

/-- **Settled Theorem C (Direct Un-Automorphised Length-13/14 Miller-Schupp Equivalences,
Wada Meridian Triviality, and Shehper-Lisitsa Stabilization Reduction)**:
establishes direct `ACEquiv` equivalences (without outer `Aut(F_2)` automorphisms) linking `AK(3)`
to `MS(3, y x² y)` and `MS(3, y⁻¹ x² y⁻¹)`, `Higman₂(2, 2)` to `MS(2, y x² y⁻¹ x⁻²)`, and
`MS(2, y x² y x⁻²)` to `MS(2, x⁻² y⁻¹ x² y⁻¹)`; proves `PresentsTrivialGroup` across all six
length-14 Miller-Schupp benchmarks; proves `ACTrivial` of `P_MMS(w)` for all three Wada meridian
generators `w ∈ {x, y, z}`; and proves the exact 1-stabilized and multi-stabilized equivalence
between `P_MMS(x⁻¹ y z)` and `shehperLisitsaPresentation`. -/
@[open_question, search_keys "Miller-Schupp presentation" "arXiv:2607.23611" "Wada meridian"
  "Myasnikov-Myasnikov-Shpilrain" "Shehper-Lisitsa"]
def DirectLengthFourteenMillerSchuppEquivalencesAndWadaMeridians : Prop :=
  ACEquiv (akbulutKirbyPresentation 3) millerSchuppThreePos ∧
  ACEquiv (akbulutKirbyPresentation 3) millerSchuppThreeNeg ∧
  ACEquiv (higmanTwoGenPresentation 2 2) millerSchuppTwoAlt ∧
  ACEquiv millerSchuppTwoPos millerSchuppTwoInv ∧
  (PresentsTrivialGroup millerSchuppThreePos ∧
    PresentsTrivialGroup millerSchuppThreeNeg ∧
    PresentsTrivialGroup (higmanTwoGenPresentation 2 2) ∧
    PresentsTrivialGroup millerSchuppTwoAlt ∧
    PresentsTrivialGroup millerSchuppTwoPos ∧
    PresentsTrivialGroup millerSchuppTwoInv) ∧
  (∀ m : Fin 3, ACTrivial (mmsPresentation (FreeGroup.of m))) ∧
  ((ACTrivial (mmsPresentation shehperLisitsaWord) ↔
      ACTrivial (stabilizePresentation shehperLisitsaPresentation)) ∧
    (StablyACTrivial (mmsPresentation shehperLisitsaWord) ↔
      StablyACTrivial shehperLisitsaPresentation))

theorem directLengthFourteenMillerSchuppEquivalencesAndWadaMeridians_proved :
    DirectLengthFourteenMillerSchuppEquivalencesAndWadaMeridians :=
  ⟨akbulutKirby_three_acEquiv_millerSchuppThreePos,
   akbulutKirby_three_acEquiv_millerSchuppThreeNeg,
   higmanTwoTwo_acEquiv_millerSchuppTwoAlt,
   millerSchuppTwoPos_acEquiv_millerSchuppTwoInv,
   all_six_lengthFourteen_millerSchupp_present_trivial_group,
   mmsPresentation_acTrivial_of_meridian,
   mms_shehperLisitsa_stabilization_iff⟩

/-! ### Open Frontier Conjectures -/

/-- **Open Frontier Question (Akbulut-Kirby `AK(3)` Trivialization)**:
Is the minimal length-13 Akbulut-Kirby presentation
`AK(3) = ⟨x, y | x y x y⁻¹ x⁻¹ y⁻¹, x³ y⁻⁴⟩` unstabilized Andrews-Curtis trivial? -/
@[open_question, search_keys "Andrews-Curtis conjecture" "Akbulut-Kirby" "AK(3)"]
def AndrewsCurtisAkbulutKirbyThreeTrivialization : Prop :=
  ACTrivial (akbulutKirbyPresentation 3)

/-- **Open Frontier Question (Full Akbulut-Kirby Family Conjecture, 1985)**:
Is `akbulutKirbyPresentation n` unstabilized Andrews-Curtis trivial for every `n : ℕ`
(settled here for `n ≤ 2`, open for `n ≥ 3`)? -/
@[open_question, search_keys "Akbulut-Kirby presentation" "AK(n)" "Andrews-Curtis conjecture"]
def AndrewsCurtisAkbulutKirbyFamilyConjecture : Prop :=
  ∀ n : ℕ, ACTrivial (akbulutKirbyPresentation n)

/-- **Open Frontier Question (Unstabilized Andrews-Curtis Conjecture, 1965)**:
Is every balanced presentation of the trivial group transformable to the canonical trivial
presentation by elementary Andrews-Curtis moves `AC1`–`AC3` without generator stabilization? -/
@[open_question, search_keys "Andrews-Curtis conjecture" "balanced presentation of trivial group"]
def GlobalUnstabilizedAndrewsCurtisConjecture : Prop :=
  ∀ (r : ℕ) (P : BalancedPresentation r), PresentsTrivialGroup P → ACTrivial P

/-- **Open Frontier Question (Stable Andrews-Curtis Conjecture, 1965)**:
Is every balanced presentation of the trivial group stably Andrews-Curtis trivial (allowing
generator stabilizations and destabilizations, equivalently pure forward `StabChain`
stabilizations by `stablyACTrivial_iff_exists_stabChain_acTrivial`)? -/
@[open_question, search_keys "stable Andrews-Curtis conjecture" "4-dimensional handlebody"]
def GlobalStableAndrewsCurtisConjecture : Prop :=
  ∀ (r : ℕ) (P : BalancedPresentation r), PresentsTrivialGroup P → StablyACTrivial P

end TruthMines.AndrewsCurtisConjecture
