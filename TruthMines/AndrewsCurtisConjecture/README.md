# The Andrews-Curtis Conjecture, Akbulut-Kirby & Miller-Schupp Frontier Equivalences, and Wada-MMS Barriers

Pure-kernel Lean 4 formalization (`0 sorry`, `0 axiom`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) for the **Andrews-Curtis Conjecture**
(J. J. Andrews and M. L. Curtis, *Amer. Math. Monthly* 72, 1965, 27–32) and the
**Akbulut-Kirby**, **Higman-Neumann**, **Miller-Schupp**, and **Myasnikov-Myasnikov-Shpilrain /
Shehper-Lisitsa** candidate counterexample hierarchies.

## Mathematical Contributions

1. **Minimal Elementary Andrews-Curtis Calculus & Abelianization `GL_r(ℤ)` Unimodularity Barrier
   (`ElementaryMovesAndAbelianizationBarrier.lean`)**
   - Formalizes `BalancedPresentation r := Fin r → FreeGroup (Fin r)` and the minimal three-rule
     elementary move relation `ACStep` (`invert`, `mulRight` for `i ≠ j`, and single-generator
     `conjGen`), deriving arbitrary-word conjugation (`acEquiv_conjWord`), left-multiplication
     (`acEquiv_mulLeft`), the **six-stage relator swap** (`acEquiv_swap`, proving that relator
     permutations require no extra axiom), and symmetry (`ACEquiv.symm`).
   - Formalizes generator stabilization `stabilizePresentation` and cross-rank `StableACEquiv`,
     proving invariance of `PresentsTrivialGroup` (`presentsTrivialGroup_iff_of_stableACEquiv`)
     and the **Abelianization `GL_r(ℤ)` Unimodularity Barrier**
     (`det_exponentMatrix_abs_eq_of_stableACEquiv`, `abs_det_exponentMatrix_eq_one_of_stablyACTrivial`):
     `|(exponentMatrix P).det| = 1` for every `StablyACTrivial` balanced presentation.

2. **All-Parameter Group-Theoretic Triviality, Universal Quotient Collapse, Destabilization
   Elimination, and the Wada-MMS Meridian Theorem (`QuotientCollapseAndWadaMeridianBarriers.lean`)**
   - Proves unconditionally that every Akbulut-Kirby presentation
     $AK(n) = \langle x, y \mid x y x y^{-1} x^{-1} y^{-1},\; x^n y^{-(n+1)} \rangle$ presents the
     trivial group for **all** $n \in \mathbb{N}$ (`akbulutKirby_presents_trivial_group`), every
     two-generator Higman-Neumann presentation
     $\mathrm{Higman}_2(n, k) = \langle x, y \mid x^{-1} y^n x y^{-(n+1)},\; y^{-1} x^k y x^{-(k+1)} \rangle$
     presents the trivial group for **all** $n, k \ge 1$ (`higmanTwoGen_presents_trivial_group`),
     and `millerSchuppTwoPos` presents the trivial group (`millerSchuppTwoPos_presents_trivial_group`).
   - Deduces the **Universal Quotient and Representation-Variety Collapse Barrier**
     (`universal_quotient_representation_collapse`, `akbulutKirby_quotient_collapse_barrier`): for
     every target group $H$ (finite, nilpotent/Magnus lower-central-series quotient, solvable, or
     linear), the relator-vanishing homomorphism set $\mathrm{Hom}_{\mathrm{rel}}(AK(n), H)$
     collapses to $\{1\}$, matching `trivialPresentation 2` identically and ruling out any
     quotient-group or representation-counting obstruction on $AK(n)$ ($n \ge 3$).
   - Proves **Church-Rosser Destabilization Elimination**
     (`stableACEquiv_iff_exists_stabChain_acEquiv`, `stablyACTrivial_iff_exists_stabChain_acTrivial`):
     arbitrary interleaved stabilizations and destabilizations normalize to pure forward
     `StabChain` stabilizations followed by same-rank `ACEquiv`.
   - Proves **Two-to-Three Generator Graph-Stabilization Equivalence**
     (`acTrivial_threeGen_graph_stabilization_iff`) without an extra Tietze substitution axiom,
     unconditional **`ACTrivial` of `mmsPresentation (FreeGroup.of m)` for all three Wada meridian
     generators** $w \in \{x, y, z\}$ (`mmsPresentation_acTrivial_of_meridian`), and the exact
     1-stabilized and multi-stabilized equivalence between $P_{\mathrm{MMS}}(x^{-1} y z)$ and the
     length-25 Shehper-Lisitsa presentation `shehperLisitsaPresentation`
     (`shehperLisitsaPresentation_explicit`, `mms_shehperLisitsa_stabilization_iff`; cf. Shehper
     et al., `arXiv:2408.15332`, and Lisitsa, `arXiv:2501.18601` / *J. Comput. Algebra* 16, 2025).

3. **Zero-`native_decide` Pure-Kernel Replay & Direct `ACEquiv` Equivalences Across the Length-13/14
   Frontier (`KernelReplayAndLengthFourteenFrontier.lean`)**
   - Implements a segmented `Bool × Bool` reduced-word replay engine (`wordReduce`, `checkSegments`,
     `acEquiv_of_checkSegments`) evaluated purely by `rfl` inside the Lean kernel.
   - Certifies unstabilized `ACTrivial` for `AK(0)`, `AK(1)`, and `AK(2)`
     (`akbulutKirby_le_two_acTrivial`), up to the sharp $n \le 2$ boundary before open $AK(3)$.
   - Strengthens Theorems 3–4 of Carreras (`arXiv:2607.23611`, July 2026) from outer-automorphism
     $\Sigma = \mathrm{Aut}(F_2)$ orbit equivalence to **direct un-automorphised `ACEquiv`
     equivalences** across the length-13/14 benchmark frontier:
     * `akbulutKirby_three_acEquiv_millerSchuppThreeNeg`: $AK(3) \sim_{\mathrm{AC}} MS(3, y^{-1} x^2 y^{-1})$,
     * `akbulutKirby_three_acEquiv_millerSchuppThreePos`: $AK(3) \sim_{\mathrm{AC}} MS(3, y x^2 y)$,
     * `millerSchuppThreePos_acEquiv_millerSchuppThreeNeg`: $MS(3, y x^2 y) \sim_{\mathrm{AC}} MS(3, y^{-1} x^2 y^{-1})$,
     * `higmanTwoTwo_acEquiv_millerSchuppTwoAlt`: $\mathrm{Higman}_2(2, 2) \sim_{\mathrm{AC}} MS(2, y x^2 y^{-1} x^{-2})$,
     * `millerSchuppTwoPos_acEquiv_millerSchuppTwoInv`: $MS(2, y x^2 y x^{-2}) \sim_{\mathrm{AC}} MS(2, x^{-2} y^{-1} x^2 y^{-1})$.
   - Deduces unconditional `PresentsTrivialGroup` across **all six** length-14 Miller-Schupp
     benchmarks (`all_six_lengthFourteen_millerSchupp_present_trivial_group`) and exact
     non-weakening `ACTrivial` equivalences collapsing the six length-14 cases to at most three
     direct `ACEquiv` classes (`lengthFourteen_millerSchupp_threeClass_reduction`).

## Module Layout

| File | Role |
| --- | --- |
| `ElementaryMovesAndAbelianizationBarrier.lean` | Minimal `ACStep` / `ACEquiv` / `StableACEquiv` calculus, derived 6-stage relator swap, homomorphism invariance, and `GL_r(ℤ)` abelianization determinant barrier |
| `QuotientCollapseAndWadaMeridianBarriers.lean` | All-parameter triviality & quotient collapse for `AK(n)` and `Higman₂(n, k)`, `StabChain` destabilization elimination, graph-stabilization equivalence, Wada-MMS meridian theorem, and Shehper-Lisitsa reduction |
| `KernelReplayAndLengthFourteenFrontier.lean` | Segmented pure-kernel reduced-word certificate replay (`0 native_decide`), `AK(0)`–`AK(2)` `ACTrivial` proofs, and direct `ACEquiv` equivalences across the length-13/14 Miller-Schupp frontier |
| `Questions.lean` | `#frontier` `@[open_question]` declarations for settled theorems and open Andrews-Curtis / `AK(3)` / `AK(n)` targets |

## Verification

From the repository root (with `lake` and `python3` in `PATH`):

```bash
lake build TruthMines.AndrewsCurtisConjecture.Questions
python3 -E -B tools/verify_lean.py --compiled \
  TruthMines/AndrewsCurtisConjecture/ElementaryMovesAndAbelianizationBarrier.lean \
  TruthMines/AndrewsCurtisConjecture/QuotientCollapseAndWadaMeridianBarriers.lean \
  TruthMines/AndrewsCurtisConjecture/KernelReplayAndLengthFourteenFrontier.lean \
  TruthMines/AndrewsCurtisConjecture/Questions.lean
python3 -E -B tools/check_submission.py --diff upstream/main
```
