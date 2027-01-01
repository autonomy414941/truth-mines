# Hypercube `C₆` edge Turán density upper bound (`π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`)

This directory contains a complete Lean 4 formalization of a new upper bound on the edge Turán density of the 6-cycle `C₆` in the `n`-dimensional hypercube `Qₙ`:

$$\operatorname{edgeDensity}(G) \le \frac{36{,}037{,}459}{100{,}663{,}296} + \frac{236{,}320{,}301}{2^{20}(n-1)} + \frac{1{,}394{,}529}{2^{20}(n-2)} + \frac{393{,}955}{2^{20}(n-3)} \le \frac{179}{500} + \frac{228}{n - 3}$$

for every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`, where `edgeDensity G = |E(G)| / (n · 2^{n-1})`. In particular:

* `edgeDensity G < 36577 / 100000 = 0.36577` for all `n ≥ 29347` (strictly improving Baber 2012);
* `edgeDensity G < 3649 / 10000 = 0.3649` for all `n ≥ 33047`;
* `edgeDensity G < 179 / 500 = 0.358` for all `n ≥ 24000000000`, and `hypercube_c6_asymptotic_exact_bound` yields `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`.

## Background and standing record

Erdős asked whether `ex(Qₙ, C₆) = o(e(Qₙ))` (Erdős Problem #666). That qualitative question was settled negatively by Chung (1992) and Brouwer, Dejter, and Thomassen (1993), who proved `π_e(C₆) ≥ 1/4`, and Conder (1993), who 3-colored `E(Qₙ)` with no monochromatic `C₆`, giving `C₆`-free subgraphs of edge density at least `1/3` for all `n ≥ 3`.

On the upper-bound side, Chung (1992) proved `π_e(C₆) ≤ √2 - 1 ≈ 0.4142`, Balogh, Hu, Lidický, and Liu (2014) proved `0.3755` via flag algebras on `Q₃`, and Baber (2012, `arXiv:1201.3587`, Theorem 4.1) proved the preprint upper bound `π_e(C₆) ≤ 0.36577` via flag algebras on `Q₄` (also cited in Pejić, `arXiv:2608.12237`, Aug 2026). A prior Lean 4 formalization (`nil-commits/hypercube-c6-turan-lean4`, Nov 2026; mirrored in `nil-commits/Arithmetica4`) established `0.3649`.

Our bound `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500 = 0.358` (exact rational slack ceiling `36037459 / 100663296 ≈ 0.35799999`, max observed clean-`Q₄` value `36014547 / 100663296 ≈ 0.35777238`) strictly improves both bounds, uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and checks the entire finite certificate inside the Lean kernel (`decide +kernel`, zero `sorry`, zero `native_decide`).

## Proof architecture

1. **Zero-density `Q₂` subcube reduction (`Defs.lean`, `ZeroDensity.lean`)**:
   A 2-face (`Q₂` subcube) of a `C₆`-free subgraph `G ≤ Qₙ` is *dirty* if it has at least 3 edges (a `P₃` path or a `C₄` cycle). Any base edge lying in two dirty `Q₂` faces gives two opposite 3-edge paths whose union forms a `C₆` in the `Q₃` spanned by their three directions; hence at most `4 / (n - 1)` of all oriented `Q₂` subcubes are dirty (`dirtyOrientedQ2_density_le`).
2. **Exact integer `Q₁` and `Q₂` flag-algebra SDP certificate (`Core.lean`, `CertData.lean`, `CertU2Check.lean`, `CertTablesCheck.lean`, `CertMath.lean`)**:
   We evaluate a scaled integer test function `ψ(H)` on all `C₆`-free subgraphs `H ≤ Q₄` built from:
   * a `Q₁`-rooted SDP block (`M₁ = F₁ F₁ᵀ`, with 7 clean extensions of rank `≤ 3` for the empty `Q₁` type and 4 clean extensions of rank `≤ 2` for the edge `Q₁` type, diagonal bound `D₁ = 1394529`),
   * a `Q₂`-rooted SDP block (`M₂ = F₂ F₂ᵀ`, across the 4 clean `Q₂` types with `122 / 80 / 51 / 56` clean extensions and factor ranks `2 / 7 / 0 / 6` packed into 7 columns, diagonal bound `D₂ = 393955`), verified for all `12,339` upper-triangular `(i ≤ j)` pairs of Types 0, 1, and 3 (`258` diagonal + `12,081` off-diagonal) via `TruthMines.Core.Verification.KroneckerPacking` (`CertU2Check.lean`), and
   * exact integer upper-bound pruning tables over all `768` clean `Q₃` masks (35 canonical `Aut(Q₃)` orbits: 23 pruned by upper bound, 12 surviving roots) and 24 parallel `decide +kernel` branch-and-bound shards (`Shard*.lean`), exploiting `Aut(Q₄)` symmetry (`384 = 2⁴ · 4!` elements) and facet stabilizer orbits.
3. **Hypercube geometry, invariance, and soundness (`Geometry.lean`, `Sound.lean`)**:
   Establishes `Aut(Q₄)`-invariance of `ψ`, proves `ψ(H) ≤ 36037459` for every clean `C₆`-free `H ≤ Q₄` (every `Q₂` 2-face has at most 2 edges), and adds the dirty-face slack `G_DIRTY = 236320301` per dirty `Q₂` face to obtain `any_c6free_q4_psi_le` for every `C₆`-free `H ≤ Q₄`.
4. **Averaging over `Qₙ` (`Averaging.lean`, `Main.lean`, `Questions.lean`)**:
   Averages `any_c6free_q4_psi_le` over all `n(n-1)(n-2)(n-3) · 2^{n-4}` oriented `Q₄` subcubes of `Qₙ`. Positive semidefiniteness of `M₁` and `M₂` makes the cross-pair flag sums nonnegative up to the `O(1/(n-2))` and `O(1/(n-3))` diagonal overlap corrections (`D₁`, `D₂`), while `dirtyOrientedQ2_density_le` bounds the dirty-face term by `O(1/(n-1))`.

## Verification

Build and audit the entire module family and standalone certificate verifier from the repository root:

```bash
lake build TruthMines.Results.HypercubeC6Turan.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Results/HypercubeC6Turan/*.lean
python3 -O -B experiments/hypercube-c6-turan/verify_certificate.py
python3 -O -B -m unittest discover -s experiments/hypercube-c6-turan -p 'test_*.py' -v
```


### Shared implementation

The graph, oriented-subcube, mask/automorphism geometry and incidence/Gram
averaging proofs now import [Core/Combinatorics/Hypercube](../../Core/Combinatorics/Hypercube/README.md).
The exact zero-Mathlib packing and mask/table checks and their soundness are
in [Core/Verification](../../Core/Verification/KroneckerPacking.lean).
All numerical certificate data, cycle-specific pruning and density
estimates remain here; the headline Statement and Solution are unchanged.
