# Matrix Multiplication in Unbounded-Fan-In Functional Circuits and Transdichotomous Word RAM (`BitLevelMatrixMultiplication`)

Formalizes characteristic-free product-gate elimination for unbounded-fan-in functional circuits over
arbitrary fields, sharp 3D monomial Kronecker packing degree bounds, and uniform signed-integer
transdichotomous `BitVec W` Word-RAM upper and lower bounds (using formal bilinear schemes of
exponent $\omega_{\mathbb{Q}} \le 9 / 4$ from Laderman, *Bull. Amer. Math. Soc.* 82(1):126–128,
1976; `TruthMines/TetrahedronCircuitExponent/RectangularMatMul.lean`).

## Main Results

1. **Characteristic-Free Unbounded-Fan-In Product-Gate Elimination Over Every Field**
   (`UnrestrictedWorkspaceAndGateElimination.lean`, `BooleanAndFiniteFieldCircuits.lean`:
   `UnboundedFuncCircuit.eliminateAt_exists`, `unboundedFuncCircuit_linear_subst_lower`,
   `unboundedFuncCircuit_triMatMul_ge_substitution`, `unboundedFuncCircuit_matMul_ge_two_mul_sq_sub`,
   `sigmaPiSigma_fullCube_ge_two_mul_sq_sub`, `sixVsSeven_fullCube_ge_two_mul_sq_sub`):
   Classical substitution and tensor-rank lower bounds for matrix multiplication count **fan-in-2**
   bilinear or quadratic multiplications (Alder–Strassen, *Theoret. Comput. Sci.* 15(2):201–211,
   1981; Bläser, *FOCS* 1999; Shpilka, *SIAM J. Comput.* 32(5):1285–1300, 2003; Obuchi, 2026,
   DOI `10.5281/zenodo.24809595`, Lemma 2.1 over $\mathbb{F}_2$), while bounded-depth $\Sigma \Pi \Sigma$
   results bound either the **sum of product fan-ins** $\sum_{m=1}^M d_m$ in characteristic $0$
   (Shpilka–Wigderson, *J. Comput. System Sci.* 62(4):615–632, 2001) or the **total wire count**
   $\Omega(n^2 \lambda_d(n))$ (Raz–Shpilka, *SIAM J. Comput.* 32(2):488–513, 2003). When counting
   **unbounded-fan-in product gates** $M = C.\mathrm{size}$ (top fan-in of $\Sigma \Pi \Sigma$, or
   AND-gate count of $\Sigma_\oplus \Pi_\wedge \Sigma_\oplus$ over $\mathbb{F}_2$), a single
   fan-in-$d$ product gate achieves bilinear tensor rank $2^d - 2$ (`xorAndXor_single_gate_rank_sharp`,
   `sigmaPiSigma_oneHot_powerRank_le`) and $M = n^2$ product gates of fan-in
   $\lceil \log_2 n \rceil + 2$ suffice on all $\le 1$-hot matrix pairs
   (`exists_xorAndXor_oneHot_n_sq`, matching the Frobenius collapse above $2^d \le |F|$ of
   `functional_multiCircuit_powerRank_le_twice_mulGates_of_mulDepth_le` and
   `exists_depthTwo_oneHot_f2_171_rank_gt_twice_mul`). Because setting a wire of a fan-in-$d$ gate
   ($d \ge 3$) to a nonzero constant $c \neq 0$ leaves a degree-$(d - 1)$ product $c \prod L_w$,
   `UnboundedFuncCircuit.eliminateAt_exists` instead annihilates an active wire (`0 * ∏ = 0`) and
   combines outer-row/column elimination with post-annihilation inner-slice specialization and
   discrete 2-jet extraction to prove
   $$\max((P+R-1)Q,\; (P+Q-1)R,\; (Q+R-1)P) \le C.\mathrm{size}$$
   (in particular $2 n^2 - n \le C.\mathrm{size}$ for $n \times n$ matrix multiplication) over
   **every** field `K` (`[Field K]`), arbitrary circuit depth, and heterogeneous unbounded fan-in.

2. **Uniform Signed-Integer Sub-Linear & Cube-Root Word-Length Transdichotomous Word-RAM Solver**
   (`CubeRootWordRAMSolver.lean`:
   `Problem.SolvedInTimeWordCapacityStd`, `Problem.SolvedInTimeCubeRootWordStd`,
   `solvedInTimeWordCapacityStd_one_iff_linearWord`, `uniformWordCapacityMatMulProg_solves`,
   `intMatMulProblem_solvedInTimeWordCapacityStd`, `intMatMulProblem_solvedInTimeCubeRootWordStd`):
   Compiles cleared-denominator exact integer bilinear schemes (`ScaledIntMatMulScheme`,
   `exists_scaledIntMatMulScheme` from $\omega_{\mathbb{Q}} \le 9 / 4$), 3D Kronecker block packing,
   dual-unsigned `(X⁺, X⁻)` target-masked signed accumulation, and $k$-stage Yates butterfly
   evaluation (`yatesProg`) into a **single fixed `n`- and `W`-independent `List StdInstr` program**
   (`P`, `b`, `T` quantified outside $\forall n, (A, B), W$) solving signed $[-n^\kappa, n^\kappa]$-bounded
   $n \times n$ integer matrix multiplication (`IntMatMulProblem`) at word length
   $W \ge b \lceil n^\gamma \rceil (\lfloor \log_2 n \rfloor + 1)$ ($0 \le \gamma \le 1$) in time
   $$T(n) = O\!\left(n^{\max(2,\; 9/4 - \frac{3}{4}\gamma) + \varepsilon}\right)$$
   for every $\varepsilon > 0$ — achieving $O(n^{2 + \varepsilon})$ time at **cube-root word length**
   $\gamma = 1 / 3$ ($W = \Theta(n^{1/3} \log n)$) and coinciding at $\gamma = 1$ with
   `SolvedInTimeLinearWordStd` (`solvedInTimeWordCapacityStd_one_iff_linearWord`).
   *Comparison with Alman–Yu (*SODA 2020* / `arXiv:1911.01351`, Theorems 4–5 and Lemma 3)*: Alman
   and Yu combine constant-arity bilinear recursion with a $(2 d_a d_b d_c + d_b d_c) g$-bit word
   packing layout to multiply matrices **over a finite prime field $\mathbb{F}_p$**
   ($p \le \mathrm{poly}(w)$), invoking an external $\tilde{O}(1)$ bit-permutation subroutine
   (Brodnik–Miltersen–Munro, *WADS* 1997, Proposition 2) inside a separate non-uniform recursive
   algorithm for each fixed constant block arity $q$. Our formalization instead solves **exact
   signed integer matrix multiplication over $\mathbb{Z}$** on $[-n^\kappa, n^\kappa]$-bounded
   one-word-per-entry matrices via a single uniform `StdInstr` program with dynamic recursion depth
   $k = \Theta(\log n)$, denominator-cleared signed schemes without $\bmod\,p$ wraparound,
   carry/borrow-isolated dual-unsigned 3D slots, and self-contained `StdInstr` Yates butterflies.

3. **Sharp 3D Monomial Kronecker Degree & Shift vs. Shift-Free Word-RAM Operation Lower Bounds**
   (`UniformAndShortWordRAM.lean`, `UnrestrictedWorkspaceAndGateElimination.lean`:
   `kronecker_monomial_degree_ge_sharp`, `kronecker_monomial_degree_sharp_attained`,
   `compactKronecker3D_single_mul_extracts_matmul`, `compactKronecker3D_bitvec_extracts_matmul`,
   `noShiftWordRAM_nonlinear_gates_ge_two_mul_sq_sub`,
   `zeroNonlinearShiftMatMulProg_solves`, `singleMulShiftMatMulProg_solves`,
   `unrestrictedWorkspace_shiftFree_trace_tradeoff`,
   `obliviousControl_minimalInstr_mul_and_steps_lower`,
   `obliviousControl_fullStd_bitComplexity_lower`,
   `obliviousControl_fullStd_multiBit_wordOps_lower`,
   `obliviousControlAddr_fullStd_lsb_wordOps_lower`):
   - **Universal monomial Kronecker degree bound**: proves $\deg \ge B_1 B_2 B_3 + B_2 - 2$ for
     **every** collision-free 3D monomial Kronecker substitution across all $(B_1, B_2, B_3)$
     (matched by the entangled-polynomial slot schedule of Yu–Maddah-Ali–Avestimehr, *IEEE Trans.
     Inf. Theory* 66(7):4552–4569, 2020, who proved linear-code optimality only for $B_1 = 1$ or
     $B_3 = 1$ and within factor $2$ otherwise), reducing carry-free 3D `BitVec W` width from
     $B_1 B_3 (2 B_2 - 1) S$ (and Alman–Yu Lemma 3's $(2 B_1 B_2 B_3 + B_2 B_3) g$) to
     $(B_1 B_2 B_3 + B_2 - 1) S$.
   - **Shift vs. shift-free 2-adic separation**: direct shift-free `StdInstr.isTwoAdicDirect`
     programs require at least $2 n^2 - n$ nonlinear `{mul, bitAnd, bitOr}` instructions at **every**
     $W \ge 1$ on $\{0, 1\}$ inputs (`noShiftWordRAM_nonlinear_gates_ge_two_mul_sq_sub`), whereas
     adding right shift `.shr` alone collapses `countP isNonlinearTwoAdic` to **$0$** on $\{0, 1\}$
     inputs whenever $2(n + 1) \le 2^W$ (`zeroNonlinearShiftMatMulProg`), and using both `.shl` and
     `.shr` collapses `countP isNonlinearTwoAdic` to **$1$** (`.mul`) in $11 n^2 + 5$ steps on
     nonnegative $[0, M]$-bounded inputs under $n M^2 < 2^S$ and $(n^3 + n - 1) S + 1 \le W$
     (`singleMulShiftMatMulProg`).
   - **Unrestricted-workspace (`Int → BitVec W` + rewritable outputs) dynamic trace & word-operation
     lower bounds** (above the baseline output-writing bound $t \ge n^2 + 1$ of
     `intMatMul_solvedByStd_steps_ge_sq`):
     * shift-and-division-free `StdInstr` programs with adaptive `bltz` and indirect `load`/`store`
       satisfy $3^{M_{\mathrm{nl}}} 2^{n^2 - \lfloor n^2/4 \rfloor} \le |\mathrm{Traces}| \cdot 4^{M_{\mathrm{nl}}} 2^{2n}$,
       and control/address-oblivious `Instr` programs satisfy $M_{\mathrm{nl}} \ge 2 n^2 - n$ and
       $t + |P_0| \ge 3 n^2 - n + 1$ (witnessed by `uniformCubicMatMulProg_controlTrace_oblivious`);
     * under fixed control, addresses, and shift offsets (`execFullStdTrace`), `udiv`-free programs
       satisfy $2 n^2 - n \le 2 W T_{\mathrm{add/sub/bit}} + 2 W^2 T_{\mathrm{mul}}$ via
       Boyar–Peralta ripple-carry compilation, and over the **complete** `StdInstr` ISA (including
       `udiv`, `mul`, `shl`, `shr`, with `{one, const, bitXor, shl, shr, load, store, bltz}` free)
       multi-bit $\mathbb{F}_2$-rank proves $n^2 (\lfloor \log_2 n \rfloor + 1) \le W \cdot T_{\mathrm{nonlin}}$
       whenever $2(n + 1) \le 2^W$;
     * under **pure control-and-address obliviousness** (`execControlAddrStdTrace`, allowing
       arbitrary input-dependent `.shl`/`.shr` shift amounts), `obliviousControlAddr_fullStd_lsb_wordOps_lower`
       proves the **word-length-independent** quadratic bound
       $$n^2 \le T_{\{\mathrm{mul},\, \mathrm{udiv},\, \mathrm{bitAnd},\, \mathrm{bitOr},\, \mathrm{shl},\, \mathrm{shr}\}}$$
       at **every** word length $W \ge 1$ (`{one, const, add, sub, bitXor, load, store, bltz}` free).

## Supporting Foundations

- **`TruthMines/Core/ComputationalModels/WordRAM.lean`** (adapted from
  `anthropics/formal-math`, `3sum-apsp/EndStatement.lean`, commit `6bb031d7ec`, Apache-2.0;
  attributed in `TruthMines/Core/NOTICE` and `TruthMines/Core/LICENSE-APACHE`): `BitVec W` minimal
  (`Instr`, `exec`) and transdichotomous (`StdInstr`, `execStd`, `IntMatMulProblem`) Word-RAM
  execution semantics.
- **`TriRectangularRank.lean`**, **`KroneckerWordRAM.lean`**, **`MultiEntryInterference.lean`**, and
  **`UniformWordRAMSolver.lean`**: characteristic-free rectangular substitution rank lower bounds,
  3D block-outer-rank Schur/Maclaurin exponent balance (`schur_maclaurin_triRect_balance`),
  cleared-denominator integer bilinear schemes (`ScaledIntMatMulScheme`), finite-field zero-product
  and Walsh–Hadamard affine-agreement bounds (`card_matMul_eq_zero_le`,
  `f2_matMul_affine_agreement_le`), and fixed uniform cubic (`uniformCubicMatMulProg`, $37$
  instructions) and linear-word quadratic (`uniformQuadraticMatMulProg`, $131$ instructions)
  solvers.
