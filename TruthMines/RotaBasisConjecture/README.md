# Rota's Basis Conjecture and the Alon–Tarsi–Glynn Bridge (`TruthMines.RotaBasisConjecture`)

Pure-kernel Lean 4 formalization of **Rota's Basis Conjecture** (Gian-Carlo Rota, 1989; Huang and
Rota, *Adv. Math.* **107**:280–330, 1994), the **Huang–Rota–Onn multilinear determinant reduction**
from the Alon–Tarsi Latin-square parity problem, **Janssen's universal Latin-square triality sign
theorem**, **David Glynn's (2010) infinite-family resolution** in dimension `n = p - 1` for every
odd prime `p`, even-order reduced isotopy factorization (`AT(4) = 576`), all-characteristic
flag-compatible bases, and three method obstructions (greedy sequential deadlock, odd-dimension
Huang–Rota–Onn polynomial vanishing, and odd-order isotopy non-invariance).

## Main Verified Results

All theorems compile with zero `sorry`, zero `native_decide`, and only Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Formulations, `GL_n`-Equivariance, All-Characteristic Ranks `≤ 2`, and Greedy Sequential Barrier**
   (`TruthMines/RotaBasisConjecture/Defs.lean`):
   - `isRotaTransversal_mul_right_iff`: simultaneous right-multiplication by any invertible matrix
     `P` preserves `IsRotaTransversal`.
   - `rotaVectorSpaceConjecture_zero`, `rotaVectorSpaceConjecture_one`,
     `rotaVectorSpaceConjecture_two`, and `rotaMatroidConjecture_two`: unconditional proofs for
     all fields `K` (including `𝔽_2`, where `AT(2) = 2 ≡ 0 (mod 2)`) and all rank-2
     symmetric-exchange matroids.
   - `exists_greedy_sequential_deadlock_rank_three`: over every field `K`, extracting `n - 1 = 2`
     disjoint rainbow bases in columns `0` and `1` can leave a linearly dependent residual column `2`
     (cf. Heinig, `arXiv:1312.5953`, 2014).

2. **Computable Latin Squares, Huang–Rota–Onn Determinant Identity, and Odd-Order Vanishing Barrier**
   (`TruthMines/RotaBasisConjecture/LatinSquaresAndHuangRotaOnn.lean`):
   - `huang_rota_onn_determinant_identity`: over every commutative ring `R` and every `n : ℕ`,
     `huangRotaOnnSum A = (alonTarsiNumber n : R) * ∏ i, (A i).det`.
   - `rotaVectorSpaceConjecture_of_alonTarsi_cast_ne_zero` and
     `rotaVectorSpaceConjecture_of_alonTarsi_ne_zero`: `(AT(n) : K) ≠ 0` implies
     `RotaVectorSpaceConjecture K n`.
   - `alonTarsiNumber_eq_zero_of_odd` and `huangRotaOnnSum_eq_zero_of_odd`: for every odd `n ≥ 3`,
     `AT(n) = 0`, `ELS(n) = OLS(n)`, and `huangRotaOnnSum` vanishes identically on all matrix tuples.

3. **Janssen's Triality Sign Identity and Glynn's `n = p - 1` Infinite-Family Theorem**
   (`TruthMines/RotaBasisConjecture/GlynnPrimeMinusOneTheorem.lean`):
   - `janssen_latin_triality_sign` and `alonTarsiNumber_eq_pow_mul_rowNumber`: for every `n × n`
     Latin square `(τ, hτ)`, `latinRowSign τ * latinColSign hτ * latinSymSign hτ = (-1)^(n(n-1)/2)`,
     yielding `AT(n) = (-1)^(n(n-1)/2) * alonTarsiRowNumber n` (*J. Combin. Theory Ser. A*
     **69**:173–181, 1995).
   - `glynnPhi_eq_det_pow`, `glynn_alonTarsi_prime_sub_one_mod`, and
     `glynn_alonTarsi_prime_sub_one_ne_zero`: proves `(AT(p - 1) : ZMod p) = (-1)^((p - 1)/2) ≠ 0`
     for every odd prime `p` via direct `GL_{p-1}(𝔽_p)` reindexing and free `𝔽_p`-kernel coset
     translation (*SIAM J. Discrete Math.* **24**:394–399, 2010).
   - `rotaVectorSpaceConjecture_prime_sub_one_charZero` and
     `rotaVectorSpaceConjecture_prime_sub_one_zmod`: settles `RotaVectorSpaceConjecture` in
     infinitely many dimensions `n = p - 1` (`2, 4, 6, 10, 12, 16, 18, 22, 28, ...`) over every
     characteristic-zero field `K` and over `ZMod p`.

4. **Isotopy Factorization, Exact `AT(4) = 576`, Odd-Order Isotopy Breakdown, and Flag-Compatible Bases**
   (`TruthMines/RotaBasisConjecture/IsotopyReductionAndRankFour.lean`):
   - `alonTarsiNumber_eq_factorial_mul_normalized` (all orders) and
     `alonTarsiNumber_eq_factorial_mul_reduced` (all even orders `m + 1`).
   - `alonTarsiNumber_two` (`AT(2) = 2`), `alonTarsiNumber_four` (`AT(4) = 576`),
     `rotaVectorSpaceConjecture_four_of_two_ne_zero_of_three_ne_zero` (all fields `K` with
     `char K ∉ {2, 3}`), and `odd_order_reduced_vs_full_alonTarsi_barrier_three`
     (`reducedAlonTarsiNumber 2 = 1` vs `AT(3) = 0`).
   - `isRotaTransversal_of_upperTriangular_and_latin`: over any commutative ring `R` and any
     dimension `n`, every Latin square decomposes any `n`-tuple of upper-triangular bases with unit
     diagonals into `n` rainbow bases.

5. **Frontier Registration** (`TruthMines/RotaBasisConjecture/Questions.lean`):
   - Registers 5 settled `@[open_question]` declarations and 3 open frontier conjectures
     (`RotaBasisConjectureOverRat`, `RotaMatroidBasisConjecture`,
     `AlonTarsiEvenLatinSquareConjecture`).

## References

- N. Alon and M. Tarsi, *Colorings and orientations of graphs*, Combinatorica **12** (1992), 125–134.
- R. Huang and G.-C. Rota, *On the relations of various conjectures on Latin squares and
  straightening coefficients*, Discrete Math. **128** (1994), 225–236.
- J. C. M. Janssen, *On even and odd Latin squares*, J. Combin. Theory Ser. A **69** (1995), 173–181.
- S. Onn, *A colorful determinantal identity, a conjecture of Rota, and Latin squares*, Amer. Math.
  Monthly **104** (1997), 156–159.
- D. G. Glynn, *The conjectures of Alon–Tarsi and Rota in dimension prime minus one*, SIAM J.
  Discrete Math. **24** (2010), 394–399.
- D. S. Stones and I. M. Wanless, *How not to prove the Alon–Tarsi conjecture*, Nagoya Math. J.
  **205** (2012), 1–24.
- P. Heinig, *An online version of Rota's basis conjecture*, `arXiv:1312.5953` (2014).

## Verification

```bash
LEAN_CONCURRENCY_SLOTS=7 LEAN_MAX_MEMORY_MB=16384 \
  LEAN_PATH=".lake/build/lib/lean" \
  python3 -B tools/verify_lean.py --standalone --jobs 1 \
  --lean-bin /usr/local/bin/lean-mathlib \
  TruthMines/RotaBasisConjecture/Defs.lean \
  TruthMines/RotaBasisConjecture/LatinSquaresAndHuangRotaOnn.lean \
  TruthMines/RotaBasisConjecture/GlynnPrimeMinusOneTheorem.lean \
  TruthMines/RotaBasisConjecture/IsotopyReductionAndRankFour.lean \
  TruthMines/RotaBasisConjecture/Questions.lean

python3 -B tools/check_submission.py --diff fork/main
```
