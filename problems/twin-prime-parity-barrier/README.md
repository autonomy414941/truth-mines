Status: open

# Twin Prime Conjecture ($H_1 = 2$) and Selberg Parity Barrier

- **Branch / Draft PR**: `twin-prime-parity-barrier` (Draft PR #472 on `tomato414941/truth-mines`, HEAD `165030c85d`)
- **Verified Baseline (`165030c85d`) [Lean]**: 51 compiled Lean 4 modules under `TruthMines/TwinPrimeParityBarrier/`, 0 `sorry`, 0 `native_decide`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Completed Milestone in `165030c85d` (Module #51 `RosserMainTermDischargeAndZeroAuxPintzTwoThirds.lean`, 9,315 lines) [Lean]**:
  1. **Zero-Auxiliary-Hypothesis Conditional Twin Prime Theorem for All `ϑ > 2/3` [Lean]**: Proved `twinPrimeConjecture_of_pintzVerbatimTwoSequenceBV_gt_two_thirds` (`∀ ϑ, 2/3 < ϑ → ϑ ≤ 1 → PintzVerbatimTwoSequenceBV ϑ → TwinPrimeConjecture`).
  2. **Unconditional Rosser–Iwaniec Main-Term Discharge (`E_rosser_main` Removed) [Lean]**: Constructed `mertensEulerGamma`, compact Jurkat–Richert fixed-point iterates `(jrIterF B n, jrIterT B n)`, and discrete-to-continuous Buchstab bridge to prove `eventually_rosserMainTermAsymptoticLower` unconditionally across the `ϑ ≥ 0.605` route.
  3. **All-Residue-Class Eq. (1.5) & Concrete Slab-Piece Equidistribution [Lean]**: Formalized `PintzEq12To15VerbatimFiveSequenceBV ϑ`, `PascadiTheorem54ConcreteSlabPieceEquidistribution`, and explicit `iwaniecBaseDefectThresholdEpsDef`.
- **Active Audit & Next Milestone (Early Draft Feedback #28 on `165030c85dcb`)**:
  - Auditing Murty–Vatwani (2017, *J. Number Theory* 180, 643–659, §§3–5) verbatim against `PintzVerbatimTwoSequenceBV ϑ` (`ϑ > 1/2`), testing `S_2`, Lemma 3.4, and §5 twin-prime asymptotic under endpoint-only 2-sequence hypotheses, and calibrating external novelty under `AGENTS.md` / `REVIEW.md`.
