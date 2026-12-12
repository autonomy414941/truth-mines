# Heilbronn–Langlands Cone on `SL(2, 5)` and Lemniscate Differential Hankel Exchange (`TruthMines.HeilbronnLanglandsAndStepanovWronskian`)

Pure-kernel Lean 4 (`v4.35.0`) formalization advancing Route C of Levent Alpöge's 7 December 2026 `L`-function suite (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`) across the two core barriers left open by `TruthMines.SplitPlaceGramAndArtinCofactor`:

1. **Dual-Lattice CM Differential Exchange and Closed-Form Shifted Hankel / Gaussian–Fischer Gram Determinants on the Lemniscate Curve $Y^2 = 1 - X^4$** (`LemniscateHankelWronskianExchange.lean`), constructing concrete differential evaluation matrices with universal factorial split-prime baseline capture (`rh-outline.pdf`, Appendix A, `(A.7)–(A.11)`).
2. **Resolution of Foote–Ginsberg–Murty (*Bull. Amer. Math. Soc.* 52 (2015), §11, p. 493) on `SL(2, 𝔽₅)` and Unconditional Artin Holomorphy / Zero-Multiplicity / Zero-Simplicity Theorems** (`BinaryIcosahedralHeilbronnLanglands.lean` and `UnconditionalArtinZeroMultiplicityAndSimplicity.lean`).

## Module Summary

- **`LemniscateHankelWronskianExchange.lean`** (1,017 lines):
  - Formalizes the CM derivation `lemDeriv` ($D(X) = Y$, $D(Y) = -2X^3$) on $\mathbb{Z}[X] \times \mathbb{Z}[X]$ modelling $\mathbb{Z}[X, Y]/(Y^2 - (1 - X^4))$, origin evaluation `lemEvalOrigin` at $(0, 1)$, and the lemniscate sine Taylor sequence `lemniscateCoeff` ($A_m = (D^m X)(0, 1)$).
  - Establishes the **single-derivative split-prime non-divisibility barrier** (`lemniscate_split_prime_not_dvd_orbit`): for every split prime $p \equiv 1 \pmod 4$, $A_{p} \equiv (-1)^{(p-1)/4} \binom{(p-1)/2}{(p-1)/4} \not\equiv 0 \pmod p$ acts as a non-zero Hasse–Witt eigenvalue so $p \nmid A_{1 + m(p-1)}$ for all $m \ge 0$.
  - Constructs the **dual-lattice CM differential exchange** (`colBasis` vs. divided-power `rowBasis` under `lemDeriv^[2]`) yielding exact lower/upper triangular matrix factorizations `lemniscateHankelMatrix_shift_eq_mul` and `lemniscateHankelMatrix_a5_eq_mul`, proving:
    - `lemniscateHankelMatrix_a1_det`: $\det(A_{1 + 4i + 4j})_{0 \le i,j < n} = \prod_{k=0}^{n-1} (4k)!(4k+1)!$ for all $n \in \mathbb{N}$;
    - `lemniscateHankelMatrix_a5_det`: $\det(A_{5 + 4i + 4j})_{0 \le i,j < n} = (-1)^n \prod_{k=0}^{n-1} (4k+2)!(4k+3)!$ for all $n \in \mathbb{N}$, deriving Rubinstein's unproved `(A.10)` $a = 5, n = 8$ prime factorization `lemniscateHankelMatrix_a5_n8_factorization` ($2^{216} 3^{109} 5^{51} 7^{31} 11^{17} 13^{14} 17^8 19^7 23^5 29^2 31$);
    - `lemniscateHankelMatrix_shift_gcd_exact`: $\gcd_{r \ge 0} \det X_{1 + 4r, n} = \prod_{k=0}^{n-1} (4k)!(4k+1)!$;
    - `lemniscateFischerGram_det_mul_factorials` and `lemniscate_split_prime_hankel_gram_capture`: $(\det G) \prod_j (w_j)! = (\det X_{a,n})^2$ and quadratic-exponent split-prime baseline capture $p^{2(n - p/4) - 1} \mid \det X_{1 + 4r, n}$ for every prime $p \equiv 1 \pmod 4$, every shift $r \ge 0$, and every rank $n > p/4$.
- **`BinaryIcosahedralHeilbronnLanglands.lean`** (1,451 lines):
  - Concrete binary icosahedral group `SL2F5` ($|\mathrm{SL}(2, \mathbb{F}_5)| = 120$), group isomorphism `SL2F5.mulEquivMatrixSL2 : SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`, perfectness `SL2F5.commutator_eq_top`, non-solvability `SL2F5.not_isSolvable_SL2F5`, and all $81$ Schur orthogonality relations `sl2f5Irrep_schur_orthogonality` over `GoldenInt` ($\mathbb{Z}[\varphi]$).
  - Solvable binary tetrahedral subgroup `sl2f3Subgroup` ($|\mathrm{SL}(2, 3)| = 24$, `isSolvable_sl2f3Subgroup`), conceptual coset-squares proof `sl2f3_no_index2_subgroup` that $\mathrm{SL}(2, 3)$ has no subgroup of cardinality $12$ (certifying non-monomiality of its faithful 2D character $\psi_2$), and Frobenius induction `frobenius_ind_sl2f3_psi2`: $\mathrm{Ind}_{\mathrm{SL}(2,3)}^{\mathrm{SL}(2,5)}(\psi_2) = \eta_{2a} + \eta_{2b} + \eta_{6f}$.
  - Frobenius certification of all $13$ Hilbert-basis generators of $\mathrm{Mon}(\mathrm{SL}(2, 5))$ (`frobenius_monHilbertGen_certified`), Foote–Wales degree-$2$ monomial classification (`foote_wales_mon_deg2_classification`, $7$ vectors), and **Foote–Ginsberg–Murty §11 degree-$2$ Heilbronn–Langlands classification** (`foote_ginsberg_murty_hl_deg2_classification`, $4$ vectors), isolating $\theta_{\mathrm{HL}} = \eta_{6f} - \eta_{4f}$ as the unique non-character survivor with unfaithful non-subgroup virtual kernel of cardinality $25$ (`thetaHL_virtual_kernel_unfaithful_and_not_subgroup`).
  - Sharp unconditional holomorphy of even 2D icosahedral Artin $L$-functions up to $\operatorname{ord}_{s_0} \zeta_E \le 3$ (`hl_icosahedral_2d_holomorphy_of_zeta_ord_le_3`), certified sharp at $\operatorname{ord}_{s_0} \zeta_E = 4$ (`hl_icosahedral_2d_sharp_at_ord4`).
- **`UnconditionalArtinZeroMultiplicityAndSimplicity.lean`** (905 lines):
  - Sharp unconditional zero-multiplicity multiplier tuples `[1, 3, 3, 4, 5, 2, 2, 2, 2]` on $\mathrm{Mon}(\mathrm{SL}(2, 5))^\vee$ (`mon_sharp_zero_multiplicity_theorem`) vs. `[1, 3, 3, 4, 5, 2, 2, 4, 2]` on $\mathrm{HL}(\mathrm{SL}(2, 5))^\vee$ (`hl_sharp_zero_multiplicity_theorem` and `hl_eight_of_nine_full_degree_unconditional`), proving **8 of 9 irreps achieve full-degree zero-multiplicity bounds unconditionally** without Artin's conjecture (upgrading $\eta_{4f}$ from $2$ to $4$), plus cofactor non-vanishing at saturation (`faithful_saturation_cofactor_rigidity`).
  - Quantifier-complete Dedekind subfield blindness `dedekind_subfield_blindness_all_nontrivial_subgroups` across **every** non-trivial subgroup $H \le \mathrm{SL}(2, \mathbb{F}_5)$ ($H \ne \bot$).
  - Unconditional zero-simplicity reduction across all $9$ irreducible $\mathrm{SL}(2, 5)$ Artin $L$-functions (`hl_all_nine_irrep_automorphic_identities`, `unconditional_gl1_hecke_dominator_bounds`, `unconditional_all_nine_zero_simplicity_of_gl1_simple`, `no_single_hl_generator_dominates_eta3a`, `hl_simple_zero_complete_classification`, and `monomial_alone_allows_simultaneous_2d_zeros_and_poles`).
- **`Questions.lean`**:
  - Registers the three settled theorem suites and the open frontier conjecture `EvenBinaryIcosahedralArtinHolomorphyAndSimplicityConjecture`.

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.HeilbronnLanglandsAndStepanovWronskian
python3 tools/verify_lean.py --compiled --allow-no-theorems TruthMines/HeilbronnLanglandsAndStepanovWronskian.lean TruthMines/HeilbronnLanglandsAndStepanovWronskian/*.lean
python3 tools/check_submission.py --diff upstream/main --skip-frontier
```
