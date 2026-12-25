# Full-`ℤ` Automorphism Invariance and Benchmark & Length-14 Representative Merges for the Andrews–Curtis Conjecture

This package formalizes in Lean 4 (`FreeGroup (Fin r)` under elementary moves `AC1` inversion,
`AC2` right multiplication, and single-generator `AC3` conjugation, with zero `sorry` and zero
`native_decide`) three theorem families on parametric automorphism invariance and equivalence-class
merges for balanced presentations of the trivial group, advancing results and benchmarks of
Miller–Schupp (*Contemp. Math.* 250, 1999), Panteleev–Ushakov (*arXiv:1609.00325*, 2016),
Shehper et al. (*NeurIPS 2025*, *arXiv:2408.15332*), Fagan, Tarquini, Shehper, Manko, Gruen,
Huang, Butbaia, Passaro, and Gukov (*The Two-Hump Problem*, *ICML 2026*, PMLR v306 `fagan26a` /
*arXiv:2606.21611*), Carreras (*arXiv:2607.23611*, July 2026), and Gaur (*Zenodo*
`10.5281/zenodo.24035724`, `pragyaangaur/andrews-curtis-conjecture`, November 2026).

## Module Chain & Supporting Infrastructure

The 8 modules form a single clean dependency chain supporting Results 1–3 below:
- `Statement.lean`: core definitions (`BalancedPresentation r`, `ACStep`, `ACEquiv`, `ACTrivial`,
  `applyAut`, presentation families, and benchmark targets) and closed `Claim.*` statements.
- `BaumslagSolitarTransvections.lean`: inner-automorphism invariance `acEquiv_innerAut` and
  `BS(n, n + 1)` transvection invariance
  (`acEquiv_autTransvectionX_baumslagSolitar`, `acEquiv_bsTransvection`, `acEquiv_millerSchupp_psi`).
- `NielsenAutF2Generation.lean`: classical rank-2 `Aut(F₂)` generation
  `nielsenAutF2_eq_top : NielsenAutF2 = ⊤` (Nielsen 1924, formalized as supporting infrastructure).
- `SolitarBurnsMacedonskaTower.lean`: two-parameter `SBM(m, n)` invariance (`Aut⁺(F₂)` for all
  `m, n ∈ ℤ`; full `Aut(F₂)` on `SBM(n, n)`, `SBM(n, -(n + 1))`, `SBM(2, n)`), full `Aut(F₂)`
  invariance of `P₁(n)`, and `P₁(n) ~_{AC} P₆(n)` (`millerSchuppP1_acEquiv_millerSchuppP6`).
- `HybridTowersAndUniversalMillerSchuppOne.lean`: twisted-reflection invariance
  `acEquiv_autTwistedReflectY_twistedBS`, hybrid generation `hybridAutF2_eq_top`, full `Aut(F₂)`
  invariance of `H(a, n)`, `P₂(n)`, `P₅(n)`, and `AK(n)`, parametric `P₂(n) ~_{AC} P₅(n)`
  (`millerSchuppP2_acEquiv_millerSchuppP5`) and its two-parameter generalization
  `millerSchuppGenP2_acEquiv_millerSchuppGenP5`, and the four `P₂(n) ~_{AC} P₅(n)` benchmark merges
  `collapse_18_3_to_18_1` .. `collapse_24_4_to_24_1`.
- `LengthFourteenAndBenchmarkCollapses.lean`: pure-kernel bounded atomic replay engine
  (`acEquiv_of_checkAtomicSegments`), `millerSchupp_acEquiv_psiWord`, 20 `BS(n, n + 1)` transvection
  merges (`n ∈ {6, 7}`), and 2 `P₁(n) ~_{AC} P₆(n)` merges (`22_3 ~_{AC} 22_2`, `24_3 ~_{AC} 24_2`)
  on both Table-2 cells and Table-3 minimal representatives.
- `TwistedBaumslagSolitarAndLength14Census.lean`: full `Aut(F₂)`-invariance of `X1 = ⟨x, y | x⁴ y³,
  x y x y² x y⁻¹⟩ ~_{AC} T(2, 1; 3, 1)` and literal `ACEquiv` merges for the 5 secondary length-14
  block representatives (`collapse_X1_block2..4_autF2`, `collapse_X3_nonMS_block_autF2`,
  `collapse_X4_nonMS_block_autF2`).
- `Solution.lean`: public theorem bijection discharging all 57 `Claim.*` statements across Results 1–3.

## Main Results

1. **Full-`ℤ` Parametric Extensions of Carreras (2026) Theorems 1–2 and Two-Parameter `Aut(F₂)`
   Invariance (`BaumslagSolitarTransvections.lean`, `SolitarBurnsMacedonskaTower.lean`,
   `HybridTowersAndUniversalMillerSchuppOne.lean`)**:
   - **Core mechanism (`BS(n, n + 1)` transvection + twisted reflection + Nielsen generation)**:
     The parametric results below reduce `P₁(n) ~_{AC} P₆(n)` and `P₂(n) ~_{AC} P₅(n)` to
     `σ_y`-reflection invariance (`autInvertY`), which follows from combining the single
     `BS(n, n + 1)` transvection-invariance lemma `acEquiv_autTransvectionX_baumslagSolitar`
     (`psiAutX a b : (x, y) ↦ (y^a x y^b, y)` on `![x⁻¹ y^n x (y^(n+1))⁻¹, W]` for all
     `n, a, b ∈ ℤ` and `W`, giving `MS(n, w) ~_{AC} MS(n, y⁻ᵃ ψ_{a,b}(w) y⁻ᵇ)`) with rank-2
     Nielsen generation (`nielsenAutF2_eq_top`), plus an inductive ladder on `SBM(2, n)` for `P₁`
     and the twisted-reflection lemma `acEquiv_autTwistedReflectY_twistedBS` for `H(a, n)` and `P₂`.
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 1 and full `Aut(F₂)`-invariance of
     `SBM(n, n)` and `P₁(n)`** (`millerSchuppP1_acEquiv_millerSchuppP6`,
     `acEquiv_autF2_solitarBurnsMacedonska_diag`, `acEquiv_autF2_solitarBurnsMacedonska_antidiag`,
     `acEquiv_autF2_solitarBurnsMacedonska_two`, `acEquiv_autF2_solitarBurnsMacedonska_right_two`,
     `acEquiv_autF2_millerSchuppP1`): Extends `P₁(n) = MS(n, x⁻² y⁻¹ x² y) ~_{AC}
     MS(n, y x² y⁻¹ x⁻²) = P₆(n)` from `n = 2` (Carreras Theorem 1) to all `n ∈ ℤ`, and upgrades
     single-reflection `σ_y`-invariance on Solitar's length-14 presentation `14_2 = SBM(2, 2)`
     (Burns–Macedońska 1993 Candidate #1) to full `MulAut (FreeGroup (Fin 2))`-invariance across
     `SBM(n, n)`, `SBM(n, -(n + 1))`, `SBM(2, n)`, `SBM(m, 2)`, and `P₁(n)` (`∀ m, n ∈ ℤ`).
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 2 and `ℤ × ℤ` hybrid family
     `H(a, n)`** (`millerSchuppP2_acEquiv_millerSchuppP5`, `hybridAutF2_eq_top`,
     `acEquiv_autF2_hybridTower`, `millerSchuppGenP2_acEquiv_millerSchuppGenP5`,
     `acEquiv_autF2_millerSchuppP2`, `acEquiv_autF2_millerSchuppP5`, `acEquiv_autF2_akbulutKirby`):
     Extends `P₂(n) = MS(n, x⁻² y⁻¹ x² y⁻¹) ~_{AC} MS(n, y x² y x⁻²) = P₅(n)` from `n = 2`
     (Carreras Theorem 2) to all `n ∈ ℤ` (as the `a = 2` corollary of
     `MS(n, x⁻ᵃ y⁻¹ xᵃ y⁻¹) ~_{AC} MS(n, y xᵃ y x⁻ᵃ)` for all `a, n ∈ ℤ`), and establishes full
     `Aut(F₂)`-invariance and reflection dualities `a ↔ -a - 1`, `n ↔ -n - 1` for
     `hybridTower a n = ⟨x, y | x⁻¹ y^n x = y^(n+1), x^(a+1) y x⁻ᵃ y = 1⟩` across all `a, n ∈ ℤ`.
     Via `akbulutKirby n ~_{AC} hybridTower 1 n` and `millerSchuppGenP2 a n ~_{AC} hybridTower a n`,
     this recovers Panteleev–Ushakov (`arXiv:1609.00325`) Proposition 3.7 (`AK(n)` for `n > 2`) and
     the length-16 case `H(3, 2)` (§6.3 Table 3, p. 18) as special cases.

2. **26 Direct Table-3 Equivalence-Class Merges on the ICML 2026 Miller–Schupp Benchmark
   (`261 → ≤ 235` Transcribed Classes) (`LengthFourteenAndBenchmarkCollapses.lean`,
   `HybridTowersAndUniversalMillerSchuppOne.lean`, `certificates/andrews-curtis-conjecture/`)**:
   - Merges 26 independent pairs among the 261 Table-3 minimal representative presentations
     `(r₁, r₂)` of Fagan, Tarquini, Shehper, Manko, Gruen, Huang, Butbaia, Passaro, and Gukov
     (*The Two-Hump Problem: Bridging the Difficulty Gap in Mathematical Reinforcement Learning*,
     ICML 2026, PMLR v306 `fagan26a`, `https://proceedings.mlr.press/v306/fagan26a.html` /
     `arXiv:2606.21611`, Appendix F Tables 2–3, pp. 17–25; classifying the 550 presentations left
     unsolved by substitution-greedy search on the 1,190-instance Miller–Schupp dataset of Shehper
     et al., NeurIPS 2025, `arXiv:2408.15332`): 20 `BS(n, n + 1)` transvection merges, 2 parametric
     `P₁(n) ~_{AC} P₆(n)` merges at `n = 6, 7` (`22_3 ~_{AC} 22_2`, `24_3 ~_{AC} 24_2`), and 4
     parametric `P₂(n) ~_{AC} P₅(n)` merges at `n = 4..7` (`18_3 ~_{AC} 18_1`, `20_3 ~_{AC} 20_1`,
     `22_4 ~_{AC} 22_1`, `24_4 ~_{AC} 24_1`).
   - **Formalization & transcription scope**: In Lean, all 26 merges are proved on explicit Table-2
     `MS(n, w)` cells (`collapse_22_3_to_22_2` and `collapse_24_3_to_24_2` are additionally proved in
     Lean directly on Table-3 representatives via `collapse_table3_22_3_to_22_2` and
     `collapse_table3_24_3_to_24_2`). The `261 → ≤ 235` class-count bound depends on
     `collapses.json`'s transcription of Fagan et al. Tables 2–3, where `verify.py` replays 57,766
     direct atomic `AC1`/`AC2`/`AC3` moves between the 261 transcribed Table-3 representatives; every
     merged endpoint is mapped below to its exact row (`Rows 1..261`) and page (`pp. 20–25`) in
     `fagan26a.pdf` Table 3. Of the 26 merges, 22 connect classes not previously identified in
     published literature, while 4 (`#7, #13, #15, #17`) reconcile `AK(6)` / `AK(7)` equivalences
     already known mathematically since Myasnikov–Myasnikov–Shpilrain (2002) and Panteleev–Ushakov
     (2016) that Table 3 left split (contributing explicit direct Table-3 atomic AC paths and class
     accounting for those four pairs).

3. **Literal `ACEquiv` Collapse of 9 Explicit Length-14 Block Representatives to at Most 4
   `ACEquiv` Classes (`TwistedBaumslagSolitarAndLength14Census.lean`)**:
   - Proves full `MulAut (FreeGroup (Fin 2))`-invariance of `X1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩
     ~_{AC} T(2, 1; 3, 1)` (`acEquiv_autF2_length14CensusX1`, `acEquiv_autF2_twistedBSTower_two_one`)
     and literal `ACEquiv` merges for all 5 secondary block representatives
     (`collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
     `collapse_X3_nonMS_block_autF2`, `collapse_X4_nonMS_block_autF2`, plus 163,309 length-checked
     atomic moves in `certificates/andrews-curtis-conjecture/`).
   - Formally, these five theorems prove `∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ rep) target`
     for the `applyAut φ` images of the 5 secondary representatives `rep`, collapsing the **9
     explicit length-14 block representatives** (`X1`, `X1_block2..4`, `X2`, `14_1`, `X3_block2`,
     `14_2`, `X4_block2`) to **at most 4 `ACEquiv` classes** (`X1`, `X2`, `14_1 = P₂(2)`,
     `14_2 = SBM(2, 2)`). (Gaur's external 50-string census list and `D₄` block enumeration in
     `10.5281/zenodo.24035724` are not formalized in Lean, so we state only the formal `9 → ≤ 4`
     representative collapse.)

## Source-Row Mapping for All 26 Table-3 Merges (52 Endpoints in `fagan26a.pdf` Table 3, pp. 20–25)

In Fagan et al. (`fagan26a.pdf`, Appendix F Table 3, pp. 20–25, 261 rows indexed `1..261` from
`13_1` at Row 1 on p. 20 to `25_32` at Row 261 on p. 25), the 26 merged pairs correspond to:

| # | Merge (`A → B`) | Endpoint `A` (Table-3 Row, Page, `(r₁, r₂)`) | Endpoint `B` (Table-3 Row, Page, `(r₁, r₂)`) | Lean Theorem |
|---:|:---|:---|:---|:---|
| 1 | `15_14 → 15_12` | Row 17, p. 20 `(y⁻²x⁻²yx², y⁻³xyx⁻¹yx⁻¹)` | Row 15, p. 20 `(y⁻²x⁻¹y²x², y⁻¹x⁻³yxy⁻¹x)` | `collapse_15_14_to_15_12` |
| 2 | `15_12 → 21_34` | Row 15, p. 20 `(y⁻²x⁻¹y²x², y⁻¹x⁻³yxy⁻¹x)` | Row 179, p. 24 `(y⁻²x⁻¹y⁻¹x², y⁻⁶xy⁻¹xy⁻¹xy⁻¹x⁻¹yx)` | `collapse_15_12_to_21_34` |
| 3 | `15_13 → 15_15` | Row 16, p. 20 `(y⁻²x⁻²y²x, y⁻¹x⁻¹y⁻¹x⁻¹yx³)` | Row 18, p. 20 `(y⁻²x⁻²yx², y⁻³xyxyx⁻¹)` | `collapse_15_13_to_15_15` |
| 4 | `21_37 → 15_13` | Row 182, p. 24 `(y⁻²x⁻²y⁻¹x, y⁻²xy⁻¹xyxyx⁻¹y⁻¹x⁻¹y⁻¹x⁻¹y⁻¹x⁻¹)` | Row 16, p. 20 `(y⁻²x⁻²y²x, y⁻¹x⁻¹y⁻¹x⁻¹yx³)` | `collapse_21_37_to_15_13` |
| 5 | `16_6 → 16_10` | Row 24, p. 21 `(y⁻²xyxy⁻¹x⁻¹, y⁻¹x⁻¹yx⁻²yx³)` | Row 28, p. 21 `(y⁻²x²yx⁻², y⁻⁴x⁻¹y⁻¹xy⁻¹x)` | `collapse_16_6_to_16_10` |
| 6 | `17_1 → 20_9` | Row 29, p. 21 `(y⁻¹x⁻¹y⁻¹x⁻¹yx², y⁻⁵xyx⁻¹yx⁻¹)` | Row 142, p. 23 `(y⁻¹x⁻²y⁻¹x, y⁻⁷x⁻¹y⁶x)` | `collapse_17_1_to_20_9` |
| 7 | `17_1 → 20_8` | Row 29, p. 21 `(y⁻¹x⁻¹y⁻¹x⁻¹yx², y⁻⁵xyx⁻¹yx⁻¹)` | Row 141, p. 23 `(y⁻¹x⁻¹y⁻¹x², y⁻⁷x⁻¹y⁶x)` | `collapse_17_1_to_20_8` *(MMS 2002)* |
| 8 | `20_9 → 17_35` | Row 142, p. 23 `(y⁻¹x⁻²y⁻¹x, y⁻⁷x⁻¹y⁶x)` | Row 63, p. 21 `(y⁻²x⁻¹yxyx, y⁻¹x⁻¹yx⁻¹y⁻¹x⁵)` | `collapse_20_9_to_17_35` |
| 9 | `17_41 → 19_37` | Row 69, p. 21 `(y⁻²x⁻¹y⁻¹x⁻¹yx, y⁻¹x⁻¹y⁻¹x³yx⁻³)` | Row 118, p. 22 `(y⁻²x⁻²yx, y⁻¹x⁻¹yx⁻¹yx⁻¹yx²y⁻¹xy⁻¹x)` | `collapse_17_41_to_19_37` |
| 10 | `19_38 → 17_42` | Row 119, p. 22 `(y⁻²x⁻¹yx², y⁻¹x⁻¹y⁻¹x⁻¹y⁻¹xy⁻¹x⁶)` | Row 70, p. 21 `(y⁻²x⁻¹yxy⁻¹x, y⁻¹x⁻³yx⁻¹yx³)` | `collapse_19_38_to_17_42` |
| 11 | `20_12 → 19_38` | Row 145, p. 23 `(y⁻²x⁻¹yxyx, y⁻³x⁻²y²x⁻¹yxy⁻¹x⁻²)` | Row 119, p. 22 `(y⁻²x⁻¹yx², y⁻¹x⁻¹y⁻¹x⁻¹y⁻¹xy⁻¹x⁶)` | `collapse_20_12_to_19_38` |
| 12 | `21_36 → 18_6` | Row 181, p. 24 `(y⁻¹x⁻¹yx⁻¹y⁻¹x, y⁻⁷x⁻⁸)` | Row 76, p. 22 `(y⁻¹x⁻¹y⁻¹x⁻¹yx², y⁻⁶xyx⁻¹yx)` | `collapse_21_36_to_18_6` |
| 13 | `18_7 → 21_1` | Row 77, p. 22 `(y⁻¹x⁻¹y⁻¹x⁻¹yx², y⁻⁷x⁻²yx)` | Row 146, p. 23 `(y⁻¹x⁻¹y⁻¹xyx, y⁻⁸x⁷)` | `collapse_18_7_to_21_1` *(MMS 2002)* |
| 14 | `18_7 → 23_24` | Row 77, p. 22 `(y⁻¹x⁻¹y⁻¹x⁻¹yx², y⁻⁷x⁻²yx)` | Row 225, p. 25 `(y⁻¹x⁻¹y⁻¹x⁻¹y⁻¹x, y⁻⁸x⁻¹y⁷x)` | `collapse_18_7_to_23_24` |
| 15 | `21_1 → 22_13` | Row 146, p. 23 `(y⁻¹x⁻¹y⁻¹xyx, y⁻⁸x⁷)` | Row 200, p. 24 `(y⁻¹x⁻¹y⁻¹x², y⁻⁸xy⁷x⁻¹)` | `collapse_21_1_to_22_13` *(MMS 2002)* |
| 16 | `22_14 → 21_36` | Row 201, p. 24 `(y⁻¹x⁻²y⁻¹x, y⁻⁸x⁻¹y⁷x)` | Row 181, p. 24 `(y⁻¹x⁻¹yx⁻¹y⁻¹x, y⁻⁷x⁻⁸)` | `collapse_22_14_to_21_36` |
| 17 | `22_13 → 23_21` | Row 200, p. 24 `(y⁻¹x⁻¹y⁻¹x², y⁻⁸xy⁷x⁻¹)` | Row 222, p. 24 `(y⁻¹x⁻¹y⁻¹xy⁻¹x, y⁻⁸xy⁷x⁻¹)` | `collapse_22_13_to_23_21` *(MMS 2002)* |
| 18 | `23_24 → 22_14` | Row 225, p. 25 `(y⁻¹x⁻¹y⁻¹x⁻¹y⁻¹x, y⁻⁸x⁻¹y⁷x)` | Row 201, p. 24 `(y⁻¹x⁻²y⁻¹x, y⁻⁸x⁻¹y⁷x)` | `collapse_23_24_to_22_14` |
| 19 | `19_43 → 23_22` | Row 124, p. 23 `(y⁻²x⁻¹y²x²y⁻¹x⁻¹, y⁻⁵xyx⁻¹yx⁻¹)` | Row 223, p. 24 `(y⁻²x²y⁻¹x⁻¹, y⁻⁵xyx⁻¹yx⁻¹y⁻¹x⁻¹y³x²)` | `collapse_19_43_to_23_22` |
| 20 | `23_23 → 19_48` | Row 224, p. 25 `(y⁻²xy⁻¹x⁻², y⁻⁸x⁻¹y⁵xy⁻¹x⁻¹)` | Row 129, p. 23 `(y⁻²xy⁻¹x⁻²y²x, y⁻⁵xyxyx⁻¹)` | `collapse_23_23_to_19_48` |
| 21 | `22_3 → 22_2` | Row 190, p. 24 `(y⁻³xy²x⁻¹, y⁻¹x⁻⁶yx⁷)` | Row 189, p. 24 `(y⁻³xy²x⁻¹, y⁻¹x⁻⁷yx⁶)` | `collapse_22_3_to_22_2`, `collapse_table3_22_3_to_22_2` |
| 22 | `24_3 → 24_2` | Row 228, p. 25 `(y⁻¹x⁻²yx³, y⁻⁸x⁻¹y⁷x)` | Row 227, p. 25 `(y⁻³x⁻¹y²x, y⁻¹x⁻⁷yx⁸)` | `collapse_24_3_to_24_2`, `collapse_table3_24_3_to_24_2` |
| 23 | `18_3 → 18_1` | Row 73, p. 22 `(y⁻¹x⁻³y⁻¹x², y⁻⁵x⁻¹y⁴x)` | Row 71, p. 22 `(y⁻¹x⁻²y⁻¹x³, y⁻⁵x⁻¹y⁴x)` | `collapse_18_3_to_18_1` |
| 24 | `20_3 → 20_1` | Row 136, p. 23 `(y⁻¹x⁻³y⁻¹x², y⁻⁶x⁻¹y⁵x)` | Row 134, p. 23 `(y⁻³xy²x, y⁻¹x⁻⁵yx⁶)` | `collapse_20_3_to_20_1` |
| 25 | `22_4 → 22_1` | Row 191, p. 24 `(y⁻¹x⁻³y⁻¹x², y⁻⁷x⁻¹y⁶x)` | Row 188, p. 24 `(y⁻¹x⁻²y⁻¹x³, y⁻⁷x⁻¹y⁶x)` | `collapse_22_4_to_22_1` |
| 26 | `24_4 → 24_1` | Row 229, p. 25 `(y⁻¹x⁻³y⁻¹x², y⁻⁸x⁻¹y⁷x)` | Row 226, p. 25 `(y⁻¹x⁻²y⁻¹x³, y⁻⁸x⁻¹y⁷x)` | `collapse_24_4_to_24_1` |

## Comparison with Prior Art & Overlap Audit

- **Vs. Carreras (`arXiv:2607.23611`, July 2026) & Panteleev–Ushakov (`arXiv:1609.00325`, 2016)**:
  Carreras searched the canonical substitution-move (`GS`) graph of Fagan et al. and proved
  `P₁(2) ~_{AC} P₆(2)` (Theorem 1) and `P₂(2) ~_{AC} P₅(2)` (Theorem 2) at `n = 2` (giving
  single-reflection `σ_y`-invariance on `14_2` and `14_1`), while Panteleev–Ushakov proved
  `Aut(F₂)`-invariance on `AK(n)` (`n > 2`, Prop. 3.7) and the single length-16 presentation
  `H(3, 2)` (§6.3 Table 3, p. 18). Result 1 extends these equivalences and `Aut(F₂)`-invariance
  statements to all `n ∈ ℤ` and `(a, n) ∈ ℤ × ℤ`.
- **Vs. `peteracs/ac-miller-schupp` (November 2026) & Myasnikov–Myasnikov–Shpilrain (2002)
  (`0 + 14 + 8 + 4 = 26` Cell-by-Cell Audit)**:
  `peteracs/ac-miller-schupp` works against the earlier 657-cell greedy-AC list of Shehper et al.
  (*NeurIPS 2025*, `arXiv:2408.15332`, prior to Fagan et al.'s *ICML 2026* 261-class Table-3
  partition) and checks Python outer-`Aut(F₂)` orbit ties `P ~_{AC} ψ(K)` (`0` results at `n = 2`,
  `27` new `n = 3` ties to `AK(3)`, `38` ties to `AK(4..7)`, `17` ties to two `n = 7` cores, leaving
  `460` presentations open), whereas our 26 merges prove literal `ACEquiv` (`P ~_{AC} Q`) in Lean 4
  on Table-2 `MS(n, w)` cells and directly by atomic replay on Fagan et al.'s 261 Table-3 minimal
  representatives:
  - **`0 / 26` overlap with `peteracs`'s 27 new `n = 3` ties to `AK(3)`**: All 27 were already
    grouped into class `13_1` (Row 1, `34` occurrences) in Fagan et al.'s Table 2/3, and none of
    our 26 Table-3 merges involve `n = 3`.
  - **`14 / 26` merges lie inside `peteracs`'s 460 unresolved ("still open") instances** (neither
    endpoint appears in `results.tsv`): merges `#3–#5, #9–#11, #19–#26` (all 6 parametric
    `P₁ ~_{AC} P₆` and `P₂ ~_{AC} P₅` merges plus 8 `BS(6, 7)` / `BS(7, 8)` transvection merges).
  - **`8 / 26` merges** (`#1–#2, #6, #8, #12, #14, #16, #18`) connect Table-3 minimal
    representatives corresponding to `ms1040` (`n = 7`) or `AK(6)` / `AK(7)` cells where
    `peteracs` recorded Python outer-`Aut(F₂)` orbit ties `P ~_{AC} ψ(K)`. Note that for `AK(6)` and
    `AK(7)`, mathematical `Aut(F₂)`-invariance was already established by Panteleev–Ushakov (2016,
    Prop. 3.7), so for the `AK(6)` / `AK(7)` merges among these (`#6, #8, #12, #14, #16, #18`) as
    well as `#7, #13, #15, #17` below, the novelty over prior theory is the `BS(n, n + 1)`
    transvection reduction between distinct Table-3 classes together with explicit direct Table-3
    atomic AC paths and formal verification (whereas `#1–#2` connect non-`AK` `ms1040` classes).
  - **`4 / 26` merges** (`#7, #13, #15, #17`) reconcile directly on Fagan et al.'s Table-3
    representatives four `AK(6)` / `AK(7)` equivalences already known in `MS(n, w)` form since
    Myasnikov–Myasnikov–Shpilrain (2002) (`pub=yes` in `results.tsv`) that Table 3 left split.
- **Vs. Closed Repository Draft PR `#198` (`tomato414941/truth-mines#198`)**:
  Closed PR `#198` (`3,691` lines, never merged) formalized only fixed `n = 2, 3` length-13/14 `MS`
  instances, `AK(0..2)` triviality, `GL_r(ℤ)` unimodularity, and Wada–MMS meridian stabilization;
  it contained none of the full-`ℤ` parametric theorems, `NielsenAutF2 = ⊤`, the 26 Table-3
  (`L = 15..24`) merges, or Gaur's 9-block representative merges.
