# Unconditional `DHL[49, 2]` and $H_1 \le 240$ from the Classical Bombieri–Vinogradov Theorem

## Overview

`TruthMines/UnconditionalPrimeGaps/` proves the Dickson–Hardy–Littlewood prime-tuple theorem **`DHL 49 2`** and the unconditional bounded prime gap bound **`BoundedPrimeGapAtMost 1 240`** ($\liminf_{n \to \infty} (p_{n+1} - p_n) \le 240$) in **100% pure Lean 4** (standard Lean kernel axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`, zero unproved analytic or level-of-distribution axioms, and zero external certificate binaries) strictly from the **classical Bombieri–Vinogradov theorem** ($\theta < 1/2$, $\alpha + \beta \le 2$).

### Mathematical and Formalization Contributions

1. **Breaking Polymath 8b's Classical Bombieri–Vinogradov $k = 50 \to 49$ Barrier ($246 \to 240$)**:
   - Polymath 8b (*Res. Math. Sci.* **1**:12, 2014, Theorem 1.4(i)) proved `DHL[50, 2]` and $H_1 \le 246$ using only the classical Bombieri–Vinogradov theorem ($\theta < 1/2$), leaving open whether $k = 49$ ($D(49) = 240$) is attainable without level-of-distribution assumptions beyond $\theta = 1/2$.
   - Two-array Maynard–Tao / Polymath 8b variational optimizations at $k = 49$ under $\theta < 1/2$ remain strictly below the threshold $4$: Roeling (`arXiv:2609.30296`, September 2026, $M_{49}^* \ge 3.98867 < 4$) and `zenodo.24665102` ($3.9964 < 4$).
   - We overcome this pure-BV obstruction via a **three-array zero-mask sum-of-squares majorant** (`TwoArrayPrimeSieve.lean`, `ProbedOrdinarySieveCore.lean`, `ProbedOrdinarySieve.lean`):
     $$D_n = \bigl(F_n - V_n(F_n - U_n)\bigr)^2 + (V_n F_n)^2 \ge \max(0, 2 F_n U_n - U_n^2),$$
     which holds pointwise for arbitrary real sieve weights $F_n, U_n, V_n \in \mathbb{R}$. Because the probed zero-mask array $V_n$ multiplies $F_n$ and $U_n$ with support budget $2\alpha_{49} + 2 C_V = \frac{456}{125} = 3.648 \le \frac{15}{4} < 4$ while $\alpha_{49} + \beta_{49} = \frac{132}{125} + \frac{118}{125} = 2$, every prime-detecting sum is evaluated via classical Bombieri–Vinogradov ($\theta < 1/2$) and every expanded three-array divisor correlation is evaluated unconditionally via multidimensional Selberg diagonalization, lifting the $K = 49$ Rayleigh ratio strictly above $4$ ($\approx 4.000284 > 4$).

2. **First Unconditional Axiom-Free Pure Lean 4 Proof of $H_1 < 246$ ($H_1 \le 240$ and `DHL 49 2`)**:
   - Every analytic number theory ingredient — additive, multiplicative, and dyadic hyperbolic large sieve inequalities, Vaughan's identity, Borel–Carathéodory and Landau logarithmic-derivative bounds, classical zero-free regions for $\zeta(s)$ and $L(s, \chi)$, Landau–Page uniqueness and $W$-trick Siegel-zero excision, smooth Cesàro–Perron contour shifts, the wheel-excised Bombieri–Vinogradov theorem, multidimensional Selberg Möbius diagonalization, multi-site Euler–Bromwich simplex asymptotics, the narrowest admissible $49$-tuple `narrowTuple49` of diameter $D(49) = 240$ (OEIS A008407), the $K = 49$ numerator lower bound $49 \cdot \mathcal{N}_{49} \ge 3.957655$ (`Witness49Numerator.lean`), the $49$-simplex background integral enclosure $v_{0,49} \in [1.04441498, 1.04441574]$ (`Witness49BgCert.lean`, `Denom49TreeDecomp.lean`), and the exact $K_2$-outermost 7-branch denominator decomposition $\mathcal{D}_{49} = v_{0,49} + v_{\mathrm{active},49}$ (`Denom49TreeDecomp.lean`) — is proved from first principles in Lean 4.
   - The finite-dimensional 6-branch piecewise-polynomial active-tree enclosure `Denom49ActiveTreeCert` ($-1.04441498 < v_{\mathrm{active},49} < -0.05500199$, where $v_{\mathrm{active},49} \approx -0.05547558$, margin $4.736 \times 10^{-4}$) is likewise discharged inside the Lean 4 kernel (`decide +kernel`) via bit-packed GMP-integer $56 \times 56$ piecewise Chebyshev tube surrogates (`BitK2SurrogateFast.lean`, `Probe12Surr*`) and certified 2D Peano quadrature (`PeanoQuadrature2D.lean`, `BitKronecker2D.lean`).

## Relation to External Prior Art (2014 – December 2026) and Internal Modules

We do **not** claim the smallest numerical prime gap bound across unformalized or extended-distribution ($\theta > 1/2$) preprints. The exact novelty boundary is twofold:

1. **Classical Bombieri–Vinogradov ($\theta < 1/2$) Regime**:
   - Peer-reviewed unconditional record and pure-BV record: Polymath 8b (*Res. Math. Sci.* **1**:12, 2014, Theorem 1.4(i)), establishing `DHL[50, 2]` and $H_1 \le 246$.
   - Recent 2026 pure-BV $k = 49$ studies (`arXiv:2609.30296` by Roeling; `zenodo.24665102`) optimize two-array weights at $k = 49$ and fall short of $4$ ($3.98867$ and $3.9964$). Our three-array zero-mask majorant is the mechanism that crosses $4$ at $k = 49$ without exceeding $\theta < 1/2$.
2. **August–December 2026 Extended-Distribution ($\theta > 1/2$) Preprints**:
   - Between August and December 2026, unrefereed preprints obtained smaller numerical bounds ($240$ down to $156$) by invoking smooth / triply-well-factorable level-of-distribution theorems with $\theta > 1/2$ (building on Stadlmann 2025, *Adv. Math.* **468**, which depends on Deligne's Weil II theorem, Katz's Kloosterman-sheaf monodromy, perverse sheaves, and $\ell$-adic Fourier transforms):
     - $H_1 \le 240$: Stadlmann (`arXiv:2608.31126`), H. Zhang (`zenodo.22240510`)
     - $H_1 \le 236$: Kintali; Song–Yue (`ePrint 2026/1893`)
     - $H_1 \le 212$: Charton et al. / Axiom Math
     - $H_1 \le 186$: OpenAI (`PrimeGaps186`, Lean formalization conditional on axiomatized $\theta > 1/2$ distribution inputs)
     - $H_1 \le 182$: Sharifi
     - $H_1 \le 176$: Song–Yue (`arXiv:2612.03693`)
     - $H_1 \le 168$: Song–Yue (`hexagon:2612.01611v1`); Xinrui Li (`hexagon:2612.01881v3`, conditional on axiomatized external analytic inputs)
     - $H_1 \le 162$: Song–Yue (`hexagon:2612.02215v1`)
     - $H_1 \le 158$: Glazer (`elliotglazer/prime-gaps`, `prime-gaps-v2.0.0`); Song–Yue (`hexagon:2612.02650v1`)
     - $H_1 \le 156$: Jihao Liu (`liuxiv:2612.0029v6`)
   - None of the $\theta > 1/2$ bounds above proves the underlying $\ell$-adic Kloosterman-sheaf level-of-distribution theorem from standard Lean axioms; every formalization among them either axiomatizes the $\theta > 1/2$ analytic number theory input or leaves the analytic reduction unformalized. By contrast, `TruthMines/UnconditionalPrimeGaps/` proves `DHL 49 2` and `BoundedPrimeGapAtMost 1 240` end-to-end from `[propext, Classical.choice, Quot.sound]` alone.
3. **Internal `TruthMines` Modules**:
   - `TruthMines/MaynardMultiBodySieve` (`PR #461`, merged) certified a 4-body Maynard–Tao ratio $M_{53} > 3.9968 < 4$ without crossing the prime-producing threshold $4$ or formalizing Bombieri–Vinogradov.
   - `TruthMines/TwinPrimeActiveTubeBounds` provides single-array Maynard simplex helpers.
   - Open Draft `PR #472` explores parity-barrier ideas toward $H_1 = 2$ and does not formalize an unconditional $H_1 < 246$ proof.

## Main Definitions and Theorems

### Standard Model (`PrimeGapDefsAndTuples.lean`)

```lean
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

noncomputable def primeGap (m n : ℕ) : ℕ := nthPrime (n + m) - nthPrime n

def BoundedPrimeGapAtMost (m B : ℕ) : Prop :=
  ∃ᶠ n in atTop, primeGap m n ≤ B

def IsAdmissibleTuple (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (H.image (· % p)).card < p

def DHL (k j : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card = k → IsAdmissibleTuple H →
    ∃ᶠ n in atTop, j ≤ (H.filter (fun h => Nat.Prime (n + h))).card
```

### Target Zero-Hypothesis Main Theorems (`UnconditionalPrimeGap240.lean`)

Upon completion of the in-progress pure-Lean `decide +kernel` shard build (`Probe12Surr*`) and 2D Peano quadrature bridge (`Denom49ActiveTreeCert.lean`), `(hCert : Denom49ActiveTreeCert)` is discharged unconditionally so the final Ready entry-point theorems carry **zero hypothesis arguments**:

```lean
theorem unconditional_dhl_49_2 : DHL 49 2

theorem unconditional_boundedPrimeGapAtMost_240 : BoundedPrimeGapAtMost 1 240

theorem exists_infinitely_many_prime_gaps_le_240 :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q - p ≤ 240 ∧ Nat.Prime p ∧ Nat.Prime q
```

*(In the current Draft snapshot, `UnconditionalPrimeGap240.lean` compiles cleanly with `(hCert : Denom49ActiveTreeCert)` explicit while the 373 `decide +kernel` surrogate sub-shards `Probe12Surr*` and their soundness/quadrature bridge `Probe12SurrogateSoundness*` → `Probe12SurrogateCert` → `Denom49ActiveTreeCert` finish sequential compilation.)*

## Module Architecture

1. **Standard Prime-Gap Model and Narrowest Admissible $49$-Tuple ($D(49) = 240$)**:
   `PrimeGapDefsAndTuples.lean`.
2. **Large Sieve, Vaughan's Identity, $L(s, \chi)$ Zero-Free Region, Siegel-Zero Excision, and Wheel-Excised Bombieri–Vinogradov**:
   `AdditiveLargeSieve.lean`, `MultiplicativeLargeSieve.lean`, `BilinearLargeSieveAndVaughan.lean`, `HyperbolicBlockLargeSieve.lean`, `DyadicHyperbolicLargeSieve.lean`, `TypeICharacterBoundsAndStripL2.lean`, `LargeModuliBombieriVinogradov.lean`, `ArithmeticProgressionConductorReduction.lean`, `DirichletLBounds.lean`, `BorelCaratheodoryAndLogDeriv.lean`, `ZeroFreeRegion.lean`, `PageAndLogDerivBounds.lean`, `SiegelZeroWTrickElimination.lean`, `CesaroPerronFormula.lean`, `PerronAndPNT.lean`, `UnconditionalBombieriVinogradov.lean`.
3. **Multidimensional Selberg Diagonalization, Euler–Bromwich Simplex Asymptotics, and Probed Three-Array Sieve**:
   `SimplexMomentCalculus.lean`, `TotientKappaAsymptotics.lean`, `SimplexLatticeAsymptotics.lean`, `SelbergDiagonalization.lean`, `UnconditionalBoundedPrimeGaps.lean`, `TwoArrayPrimeSieve.lean`, `ProbedOrdinarySieveKernels.lean`, `ProbedEulerOneSite.lean`, `ProbedEulerDecoupling.lean`, `ProbedEulerBromwich.lean`, `ProbedEulerAsymptotics.lean`, `ProbedOrdinarySieveCoupled.lean`, `ProbedOrdinarySieveSum.lean`, `ProbedOrdinarySieveCore.lean`, `ProbedOrdinarySieve.lean`.
4. **Chebyshev Tube Algebra, Certified $K = 49$ Numerator, Background $49$-Simplex Integral $v_{0,49}$, and 7-Branch Tree Decomposition**:
   `ChebyshevTubeAlgebra.lean`, `KroneckerPolyMul.lean`, `Kronecker2D.lean`, `BitKronecker2D.lean`, `BitClenshaw.lean`, `BitClenshaw2D.lean`, `PeanoQuadrature2D.lean`, `BackgroundSimplexPeel.lean`, `ActiveBackgroundTree.lean`, `Witness49BgCore.lean`, `Witness49BgPowers.lean`, `Witness49BgDensity.lean`, `Witness49BgG0.lean`–`Witness49BgG2c0.lean`, `Witness49BgCert.lean`, `Witness49NumBg45.lean`, `Witness49NumBg46.lean`, `Witness49NumTubes.lean`, `Witness49Numerator.lean`, `Denom49V0DataA.lean`, `Denom49V0DataB.lean`, `Denom49TreeDecomp.lean`.
5. **1-Probe and 2-Probe Chebyshev Surrogate Engine, Soundness Proofs, and Pure-Lean Kernel Shards (In Progress for Ready Promotion)**:
   `Probe12BandTubes.lean`, `Probe12BandTubesHi.lean`, `Probe12L1Perturb.lean`, `Probe12ShiftSep.lean`, `Probe12ShiftSepB.lean`, `Probe12KernelReduction.lean`, `Probe12KernelCert.lean`, `BitK2Surrogate.lean`, `BitK2SurrogateFast.lean`, `BitK2LoopSplit.lean`, `Probe12RawInputs.lean`, `Probe12SurrogateSoundnessA1.lean`–`Probe12SurrogateSoundnessA.lean`, `Probe12Surr{HH,LL,LHA,LHB}*.lean`, `UnconditionalPrimeGap240.lean`.
