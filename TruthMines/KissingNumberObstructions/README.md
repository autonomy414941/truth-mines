# Low-Dimensional Kissing Number Obstructions (`5 ≤ d ≤ 8`)

For `d ≥ 1`, a finite subset `X ⊂ S^{d-1} ⊂ ℝ^d` is a **kissing configuration** (`IsKissingConfiguration d X`) if `⟨x, x⟩ = 1` for all `x ∈ X` and `⟨x, y⟩ ≤ 1 / 2` for all distinct `x, y ∈ X`. In the three lowest open dimensions (`d = 5, 6, 7`), the best known configurations come from the root systems `D₅` (`40`), `E₆` (`72`), and `E₇` (`126`), while level-2 Lasserre / three-point semidefinite bounds give `40 ≤ τ_5 ≤ 43`, `72 ≤ τ_6 ≤ 76`, and `126 ≤ τ_7 ≤ 132` (Henry Cohn, [*Kissing numbers*](https://cohn.mit.edu/kissing-numbers/); Tejasvi Singh Tomar, [`doi:10.5281/zenodo.24093811`](https://doi.org/10.5281/zenodo.24093811), November 2026).

Any configuration `X` splits canonically into its maximal centrally symmetric subset `antipodalPart X = {x ∈ X | -x ∈ X}` (`|antipodalPart X| = 2k`) and its unpaired complement `unpairedPart X = X \ antipodalPart X`. Classically, the exact antipodal kissing numbers `τ_ant(6) = 72`, `τ_ant(7) = 126`, and `τ(8) = τ_ant(8) = 240` follow from the Delsarte linear-programming bounds of V. I. Levenshtein (*Dokl. Akad. Nauk SSSR* 245(6), 1299–1303, 1979), while `τ_ant(5) = 40` was established by P. G. Boyvalenkov (*Designs, Codes and Cryptography* 3(1), 69–74, 1993; cf. V. V. Arestov and A. G. Babenko, [`arXiv:math/0306405`](https://arxiv.org/abs/math/0306405), 2003) and K. M. Anstreicher (*Discrete & Computational Geometry* 28(1), 107–114, 2002). In recent Lean 4 work on `ℝ⁵`, Uchral Nyam-Osor ([`doi:10.5281/zenodo.24383942`](https://doi.org/10.5281/zenodo.24383942), `2026-11-20`) proved `k ≤ 5` for `|X| ≥ 43` via a 3-point bound, Toya Nishiwaki ([`doi:10.5281/zenodo.24638988`](https://doi.org/10.5281/zenodo.24638988), `2026-11-29`) gave the first unconditional Lean 4 proof of `τ_ant(5) ≤ 40` (`Anti40`) together with `k ≤ 17` at `N = 41` via explicit cover enumeration, and Nyam-Osor ([`doi:10.5281/zenodo.24668793`](https://doi.org/10.5281/zenodo.24668793), [`doi:10.5281/zenodo.24763452`](https://doi.org/10.5281/zenodo.24763452), [`doi:10.5281/zenodo.24814540`](https://doi.org/10.5281/zenodo.24814540)) established `k ≤ 12` (2-point LP) at `N = 43` and conditional reductions assuming `D₅` uniqueness (`K5-ANTI40-ROOT`).

Two structural gaps remained open across these developments:

1. **Near-antipodal stability (`Nyam-Osor 2026, Section 7.2`)**: existing typed pair caps apply only to exact antipodal pairs `⟨x, y⟩ = -1` and establish no quantitative cap for near-antipodal pairs `⟨x, y⟩ ≤ -1 + ε`.
2. **Above-record antipodal pair caps in `ℝ⁶` (`73 ≤ |X| ≤ 76`) and `ℝ⁷` (`127 ≤ |X| ≤ 132`)**: no formal antipodal or near-antipodal pair caps existed for hypothetical above-record kissing configurations in dimensions `6` and `7`.

This package addresses both open directions in a self-contained, integration-free Lean 4 formalization resting solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), backed by shared spherical harmonic tensor infrastructure in [`TruthMines/Core/HarmonicTensors.lean`](../Core/HarmonicTensors.lean).

## Main verified results

1. **Shared integration-free harmonic tensor kernels ([`TruthMines/Core/HarmonicTensors.lean`](../Core/HarmonicTensors.lean))**:
   Constructs explicit symmetric traceless tensor feature maps `phi2`, `phi3`, `phi4`, and `phi5` over `Fin d` whose finite Euclidean inner products reproduce the unnormalized Gegenbauer spherical harmonic kernels on `S^{d-1}` for degrees `k = 1, 2, 3, 4, 5` and every `d ≥ 1` without Haar measure or spherical integration.
2. **Quantitative near-antipodal stability (`Defs.lean` & `AntipodalAndNearBounds.lean`)**:
   - Proves the exact matching threshold `near_antipodal_unique_partner`: pairs `{x, y} ⊆ X` with `⟨x, y⟩ < -√3 / 2` have maximum degree at most `1`, and `p` distinct unordered pairs with `⟨x, y⟩ ≤ -1 + ε` (`0 ≤ ε ≤ 1 / 10`) induce a `p`-element projective spherical code of unit bisectors `(x_i - y_i) / ‖x_i - y_i‖` with correlation threshold `s(ε) = (1 + ε) / (2 - ε)`.
   - Proves quantitative near-antipodal pair caps matching `τ_ant(d) / 2`:
     - `d = 5`: `p ≤ 20` for `0 ≤ ε ≤ 1 / 8000` (`near_antipodal_pairs_dim5_le_20`, via perturbed degree-4 harmonic budget and integer-rounding stability around `1764 / 5 = 352.8`);
     - `d = 6`: `p ≤ 36` for `0 ≤ ε ≤ 1 / 190` (`near_antipodal_pairs_dim6_le_36`);
     - `d = 7`: `p ≤ 63` for `0 ≤ ε ≤ 1 / 525` (`near_antipodal_pairs_dim7_le_63`);
     - `d = 8`: `p ≤ 120` for `0 ≤ ε ≤ 1 / 1940` (`near_antipodal_pairs_dim8_le_120`).
3. **Unconditional above-record antipodal pair caps in `ℝ⁶` and `ℝ⁷` (`TypedPairCaps.lean`)**:
   - Proves the closed-form degree-5 2-typed Schur-complement master inequality (`typed_degree5_master_pair_cap`) using `f_{UU, α}(t) = (2 / (4α - 1)) (t - 1 / 2) (t² + α t + (2α - 1) / 8)²`, deriving unconditional pair caps across all open above-record cardinalities in dimensions `6` and `7`:
     - `d = 6`: `|X| ≥ 73, 74, 75, 76 ⟹ |antipodalPart X| ≤ 56, 48, 42, 38` (`≤ 28, 24, 21, 19` pairs);
     - `d = 7`: `|X| ≥ 127, 128, 129, 130, 131, 132 ⟹ |antipodalPart X| ≤ 110, 102, 96, 92, 88, 84` (`≤ 55, 51, 48, 46, 44, 42` pairs).
   - Also records self-contained library proofs of the classical exact antipodal kissing numbers `τ_ant(5) = 40`, `τ_ant(6) = 72`, `τ_ant(7) = 126`, `τ_ant(8) = 240` (with uniform integer `E₈`-slice constructions of `D₅`, `E₆`, `E₇`, `E₈`) and elementary cover-free `ℝ⁵` Ramsey (`R(3, 3) = 6`, giving `N ≥ 41 ⟹ k ≤ 18` and `N ≥ 42 ⟹ k ≤ 17`) and single-parameter 2-point (`N ≥ 43 ⟹ k ≤ 13`) baselines.

## Modules

- `TruthMines/Core/HarmonicTensors.lean`: Shared Euclidean inner product `euclidDot`, explicit symmetric traceless tensor feature maps `phi2`, `phi3`, `phi4`, `phi5`, and PSD sum-of-squares identities for spherical Gegenbauer kernels of degrees `1..5`.
- `TruthMines/KissingNumberObstructions/Defs.lean`: Kissing configurations, antipodal/unpaired decomposition, lexicographic two-to-one projective half-code reduction, `no_obtuse_triangle`, `-√3 / 2` near-antipodal matching theorem, and bisector projective-code reduction.
- `TruthMines/KissingNumberObstructions/AntipodalAndNearBounds.lean`: Universal degree-4 projective code budget & equality rigidity, `ℝ⁵` Gram-integrality elimination, quantitative near-antipodal pair caps (`5 ≤ d ≤ 8`), and integer `E₈`-slice constructions of `D₅`, `E₆`, `E₇`, `E₈`.
- `TruthMines/KissingNumberObstructions/TypedPairCaps.lean`: Closed-form degree-5 Schur-complement master theorem, unconditional above-record antipodal pair caps in `ℝ⁶` (`73 ≤ |X| ≤ 76`) and `ℝ⁷` (`127 ≤ |X| ≤ 132`), and elementary cover-free `ℝ⁵` Ramsey `R(3, 3) = 6` / 2-point library baselines.
- `TruthMines/KissingNumberObstructions/Questions.lean`: Settled (`@[open_question]`) frontier declarations for the new near-antipodal (`5 ≤ d ≤ 8`) and `ℝ⁶`/`ℝ⁷` above-record pair caps, plus open frontier questions including `D₅` orthogonal uniqueness (`K5-ANTI40-ROOT`), `τ_5`, `τ_6`, and `τ_7`.

## Prior-art check

Checked against classical literature and public formalization repositories as of December 2026:

- **V. I. Levenshtein**, *On bounds for packings in `n`-dimensional Euclidean space*, *Doklady Akademii Nauk SSSR* 245(6), 1299–1303 (1979); **P. G. Boyvalenkov**, *Nonexistence of certain symmetric spherical codes*, *Designs, Codes and Cryptography* 3(1), 69–74 (1993) (cf. **V. V. Arestov & A. G. Babenko**, [`arXiv:math/0306405`](https://arxiv.org/abs/math/0306405), 2003); **K. M. Anstreicher**, *Improved linear programming bounds for antipodal spherical codes*, *Discrete & Computational Geometry* 28(1), 107–114 (2002): classical proofs of `τ_ant(5) = 40`, `τ_ant(6) = 72`, `τ_ant(7) = 126`, and `τ(8) = τ_ant(8) = 240`.
- **Henry Cohn**, [*Kissing numbers*](https://cohn.mit.edu/kissing-numbers/) (MIT table, archived at [`dspace.mit.edu/handle/1721.1/153312`](https://dspace.mit.edu/handle/1721.1/153312)): records the standing bounds `40 ≤ τ_5 ≤ 43`, `72 ≤ τ_6 ≤ 76`, `126 ≤ τ_7 ≤ 132`, and `τ_8 = 240`.
- **Tejasvi Singh Tomar**, *The kissing numbers in dimensions five, six and seven are at most 43, 76 and 132* ([`doi:10.5281/zenodo.24093811`](https://doi.org/10.5281/zenodo.24093811), v3, `2026-11-12`): establishes `τ_5 ≤ 43`, `τ_6 ≤ 76`, `τ_7 ≤ 132` via rational level-2 Lasserre certificates.
- **Uchral Nyam-Osor**, *A formally verified three-point bound: a kissing configuration in dimension five with at least 43 points has at most five antipodal pairs* ([`doi:10.5281/zenodo.24383942`](https://doi.org/10.5281/zenodo.24383942), v13, `2026-11-20`): proves `k ≤ 5` for `|X| ≥ 43` in `ℝ⁵` via a 3-point bound and poses near-antipodal pair stability (`⟨x, y⟩ ≤ -1 + ε`) as an open problem in Section 7.2.
- **Toya Nishiwaki**, *Eighteen antipodal pairs in a 41-point kissing configuration: Lean 4 proof and cover data* ([`doi:10.5281/zenodo.24638988`](https://doi.org/10.5281/zenodo.24638988), v1, `2026-11-29`): gives the first unconditional Lean 4 proof of `τ_ant(5) ≤ 40` (`Anti40`), proves `k ≤ 18` at `N = 41`, and further proves `k ≤ 17` (`|antipodalPart X| ≤ 34`) at `d = 5, N = 41` via cover data (stronger than our cover-free `N ≥ 41 ⟹ k ≤ 18` Ramsey baseline and implying `N ≥ 42 ⟹ k ≤ 17`).
- **Uchral Nyam-Osor**, *The unpaired part of 41- and 42-point kissing configurations in R^5 with 17 antipodal pairs, and pair caps conditional on uniqueness of the antipodal 40-point configuration* ([`doi:10.5281/zenodo.24668793`](https://doi.org/10.5281/zenodo.24668793), `2026-11-30`), *Upper bounds for line packings in R^5* ([`doi:10.5281/zenodo.24763452`](https://doi.org/10.5281/zenodo.24763452), `2026-12-02`), and *Structure of hypothetical 41–43 point kissing configurations in R^5* ([`doi:10.5281/zenodo.24814540`](https://doi.org/10.5281/zenodo.24814540), v5, `2026-12-04`): synthesizes `ℝ⁵` structural bounds including the 2-point LP bound `k ≤ 12` at `N = 43` (stronger than our single-parameter `k ≤ 13` baseline) and conditional reductions assuming `D₅` uniqueness (`K5-ANTI40-ROOT`), without treating near-antipodal stability or dimensions `d = 6, 7`.
- **Katsutoshi Hashimoto**, *Algebraic Positivity, Arnoldi–Fekete Conditioning, and Denominator-Bounded Rational Semidefinite Certificates for Spherical Codes and Kissing Numbers* ([`doi:10.5281/zenodo.24815979`](https://doi.org/10.5281/zenodo.24815979), `2026-12-04`): formalizes untyped Delsarte LP bounds `τ(1)=2, τ(2)=6, τ(3)=12, τ(4)=24, τ(8)=240, τ(24) ≤ 196560` in Lean 4 without typed antipodal pair caps or near-antipodal stability bounds in `5 ≤ d ≤ 7`.

## Reproduce

```sh
check-lean-claim --standalone --jobs 1 --timeout 600 \
  TruthMines/Core/HarmonicTensors.lean \
  TruthMines/KissingNumberObstructions/Defs.lean \
  TruthMines/KissingNumberObstructions/AntipodalAndNearBounds.lean \
  TruthMines/KissingNumberObstructions/TypedPairCaps.lean \
  TruthMines/KissingNumberObstructions/Questions.lean
python3 -E -B tools/check_submission.py --diff main
```
