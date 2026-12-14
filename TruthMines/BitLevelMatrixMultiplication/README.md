# Matrix Multiplication in General Computational Models (`BitLevelMatrixMultiplication`)

Formalizes characteristic-free unbounded-fan-in multi-gate elimination over arbitrary fields,
Frobenius and bounded-fan-in depth-3 circuit phase transitions, and transdichotomous `BitVec W`
Word-RAM upper and lower bounds separating formal multivariate polynomial circuits
(`MvPolynomial I F`, where $\omega_F = 9 / 4$) from general finite-field, unbounded-fan-in Boolean,
and bit-level Word-RAM models.

## Headline Results

1. **Characteristic-Free Unbounded-Fan-In $2 n^2 - n$ Multi-Gate Elimination Over Every Field**
   (`UnrestrictedWorkspaceAndGateElimination.lean`:
   `UnboundedFuncCircuit.eliminateAt_exists`, `unboundedFuncCircuit_linear_subst_lower`,
   `unboundedFuncCircuit_triMatMul_ge_substitution`, `unboundedFuncCircuit_matMul_ge_two_mul_sq_sub`,
   `sigmaPiSigma_fullCube_ge_two_mul_sq_sub`, `sixVsSeven_fullCube_ge_two_mul_sq_sub`):
   Extends the fan-in-2 $\mathbb{F}_2$ $2 n^2 - n$ substitution baseline (cf. Obuchi, 2026,
   DOI `10.5281/zenodo.24809595`, Lemma 2.1, `https://github.com/ObuchiYuki/f2-matmul-and-complexity`)
   to **every** field `K` (`[Field K]`), all three rectangular orientations $\langle P, Q, R \rangle$,
   arbitrary circuit depth, and **heterogeneous unbounded fan-in** `UnboundedFuncCircuit` and
   depth-3 $\Sigma \Pi^{[d]} \Sigma$ circuits. Whereas fan-in-2 elimination can set a wire of
   $L_1 \cdot L_2$ to any constant $c$ and remain affine ($c L_2$), fan-in $d \ge 3$ leaves a
   degree-$(d-1)$ product unless an active wire is specifically zeroed (`0 * ∏ = 0`); combining
   zero-wire annihilation with post-annihilation inner-slice specialization and characteristic-free
   discrete 2-jet extraction proves
   $$\max((P+R-1)Q,\; (P+Q-1)R,\; (Q+R-1)P) \le C.\mathrm{size}$$
   (in particular $2 n^2 - n \le C.\mathrm{size}$ for $n \times n$ matrix multiplication over every
   field and arbitrary fan-in).

2. **Uniform Executable Sub-Linear & Cube-Root Word-Length Transdichotomous Word-RAM Phase Transition**
   (`CubeRootWordRAMSolver.lean`:
   `Problem.SolvedInTimeWordCapacityStd`, `Problem.SolvedInTimeCubeRootWordStd`,
   `solvedInTimeWordCapacityStd_one_iff_linearWord`, `uniformWordCapacityMatMulProg_solves`,
   `intMatMulProblem_solvedInTimeWordCapacityStd`, `intMatMulProblem_solvedInTimeCubeRootWordStd`):
   Connects Laderman-type exact integer bilinear tensor-power schemes (`exists_scaledIntMatMulScheme`
   from $\omega_{\mathbb{Q}} \le 9 / 4$, cf. Laderman, *Bull. Amer. Math. Soc.* 82(1):126–128, 1976)
   with 3D Kronecker block packing (`packLeft`, `packRight`, `packTarget`), dual-unsigned signed
   accumulation (`DualPacked`), and $k$-stage Yates butterfly encoding/decoding (`yatesProg`) into a
   single fixed uniform `StdInstr` program (`P : List StdInstr`, `b : ℕ`, `T : ℕ → ℕ` quantified
   outside $\forall n, (A, B), W$) solving signed $[-n^\kappa, n^\kappa]$-bounded $n \times n$
   integer matrix multiplication at word length $W \ge b \lceil n^\gamma \rceil (\lfloor \log_2 n \rfloor + 1)$
   ($0 \le \gamma \le 1$) in time
   $$T(n) = O\!\left(n^{\max(2,\; 9/4 - \frac{3}{4}\gamma) + \varepsilon}\right)$$
   for every $\varepsilon > 0$. In particular, at **cube-root word length** $\gamma = 1 / 3$
   ($W = \Theta(n^{1/3} \log n)$), `intMatMulProblem_solvedInTimeCubeRootWordStd` achieves
   $O(n^{2 + \varepsilon})$ time on a single fixed `StdInstr` program, matching the algebraic
   3D packing threshold $\gamma_* = 1 / 3$ of `schur_maclaurin_triRect_balance` (`TriRectangularRank.lean`)
   and unifying with the $\gamma = 1$ linear-word regime via `solvedInTimeWordCapacityStd_one_iff_linearWord`.

3. **Frobenius $2^d \le |F|$ & Exact $(2^d - 2)$ Fan-In Phase Transitions**
   (`BooleanAndFiniteFieldCircuits.lean`:
   `functional_multiCircuit_powerRank_le_twice_mulGates_of_mulDepth_le`,
   `exists_depthTwo_oneHot_multiCircuit`, `exists_depthThree_oneHot_sixVsSevenCircuit`,
   `exists_depthTwo_oneHot_f2_171_rank_gt_twice_mul`, `sigmaPiSigma_oneHot_powerRank_le`,
   `xorAndXor_single_gate_rank_sharp`, `exists_xorAndXor_oneHot_n_sq`):
   Below $2^d \le |F|$, combinatorial Nullstellensatz preserves Strassen's bound
   $\operatorname{powerRank}(T, 1) \le 2 M$; right above ($d = 2$ over $\mathbb{F}_2$), explicit
   depth-$2$ `MultiCircuit` ($2 n^2 + n$ multiplications) and AND-depth-$\le 3$ `SixVsSeven.Circuit`
   ($n^2 + 2 n$ AND gates) compute $n \times n$ $\mathbb{F}_2$-matrix multiplication on all
   $\le 1$-hot matrix pairs, and on $\langle 1, 7, 1 \rangle$ $M = 3$ multiplications breach
   $\operatorname{powerRank}(\langle 1, 7, 1 \rangle, 1) \ge 7 > 2 M$. For depth-3
   $\Sigma \Pi^{[d]} \Sigma$ circuits on $\le 1$-hot binary pairs, proves the sharp bound
   $\operatorname{powerRank}(T, 1) \le (2^d - 2) M$ (attained with equality by a single fan-in-$d$
   gate over $\mathbb{F}_2$).

4. **Sharp Monomial Kronecker Degree & Shift vs. Shift-Free 2-Adic Word-RAM Separation**
   (`UniformAndShortWordRAM.lean` & `UnrestrictedWorkspaceAndGateElimination.lean`:
   `kronecker_monomial_degree_ge_sharp`, `kronecker_monomial_degree_sharp_attained`,
   `compactKronecker3D_single_mul_extracts_matmul`, `compactKronecker3D_bitvec_extracts_matmul`,
   `noShiftWordRAM_nonlinear_gates_ge_two_mul_sq_sub`,
   `zeroNonlinearShiftMatMulProg_nonlinearCount_eq_zero`, `zeroNonlinearShiftMatMulProg_solves`,
   `singleMulShiftMatMulProg_nonlinearCount_eq_one`, `singleMulShiftMatMulProg_solves`):
   Proves that every collision-free monomial Kronecker substitution for $\langle B_1, B_2, B_3 \rangle$
   has degree at least $B_1 B_2 B_3 + B_2 - 2$ (attained by the entangled-polynomial slot schedule,
   cf. Yu–Maddah-Ali–Avestimehr, *IEEE Trans. Inf. Theory* 66(7):4552–4569, 2020), halving
   asymptotic 3D carry-free block-extraction word width from $B_1 B_3 (2 B_2 - 1) S$ to
   $(B_1 B_2 B_3 + B_2 - 1) S$. On direct shift-free 2-adic `StdInstr` programs
   (`{one, const, add, sub, mul, bitAnd, bitOr, bitXor}`), 2-adic LSB extraction forces at least
   $2 n^2 - n$ nonlinear `{mul, bitAnd, bitOr}` instructions at **every** $W \ge 1$ even on
   $\{0, 1\}$ inputs; conversely:
   - adding right shift `.shr` **alone** collapses `countP isNonlinearTwoAdic` to **$0$** on
     $\{0, 1\}$ inputs whenever $2(n + 1) \le 2^W$ (`zeroNonlinearShiftMatMulProg`);
   - using **both** `.shl` and `.shr` collapses `countP isNonlinearTwoAdic` to **$1$** (a single
     `.mul`) in $11 n^2 + 5$ total steps on general nonnegative $[0, M]$-bounded inputs whenever
     the slot width satisfies $n M^2 < 2^S$ and $(n^3 + n - 1) S + 1 \le W$
     (`singleMulShiftMatMulProg`).

5. **Unrestricted-Workspace (`Int → BitVec W` + Rewritable Outputs) Word-RAM Dynamic Trace, Multi-Bit, and Word-Length-Independent Lower Bounds**
   (`UnrestrictedWorkspaceAndGateElimination.lean`:
   `unrestrictedWorkspace_shiftFree_trace_tradeoff`,
   `obliviousControl_minimalInstr_mul_and_steps_lower`,
   `obliviousControl_fullStd_bitComplexity_lower`,
   `obliviousControl_fullStd_multiBit_wordOps_lower`,
   `obliviousControlAddr_fullStd_multiBit_wordOps_lower`,
   `obliviousControlAddr_fullStd_lsb_wordOps_lower`):
   On full unrestricted `Int → BitVec W` memory with rewritable outputs (above the universal
   output-writing bound $t \ge n^2 + 1$):
   - Shift-and-division-free `StdInstr` programs with adaptive `bltz` and indirect `load`/`store`
     satisfy $3^{M_{\mathrm{nl}}} 2^{n^2 - \lfloor n^2/4 \rfloor} \le |\mathrm{Traces}| \cdot 4^{M_{\mathrm{nl}}} 2^{2n}$,
     and control/address-oblivious `Instr` programs satisfy $M_{\mathrm{nl}} \ge 2 n^2 - n$ and
     $t + |P_0| \ge 3 n^2 - n + 1$.
   - Over the **complete** `StdInstr` ISA (including `udiv`, `mul`, `shl`, `shr`):
     * under input-independent control, addresses, and shift offsets (`execFullStdTrace`),
       `{one, const, bitXor, shl, shr, load, store, bltz}` are free and multi-bit $\mathbb{F}_2$-rank
       proves $n^2 (\lfloor \log_2 n \rfloor + 1) \le W \cdot T_{\mathrm{nonlin}}$ whenever
       $2(n + 1) \le 2^W$ (giving $T_{\mathrm{nonlin}} = \Omega(n^2)$ at $W = \Theta(\log n)$ and
       $\Omega(n^{2 - \gamma})$ at $W = \Theta(n^\gamma \log n)$);
     * under **pure control-and-address obliviousness** (`execControlAddrStdTrace`, allowing
       arbitrary input-dependent `.shl`/`.shr` shift amounts), `obliviousControlAddr_fullStd_lsb_wordOps_lower`
       proves the **word-length-independent** quadratic lower bound
       $$n^2 \le T_{\{\mathrm{mul},\, \mathrm{udiv},\, \mathrm{bitAnd},\, \mathrm{bitOr},\, \mathrm{shl},\, \mathrm{shr}\}}$$
       at **every** word length $W \ge 1$ (with `{one, const, add, sub, bitXor, load, store, bltz}`
       completely free), complemented by the multi-bit bound
       $n^2 (\lfloor \log_2 n \rfloor + 1) \le W \cdot T_{\mathrm{nonXor}}$ at short word lengths
       $W < \lfloor \log_2 n \rfloor + 1$ (`2(n + 1) \le 2^W`).

## Supporting Machinery & Model Foundations

- **`TruthMines/Core/ComputationalModels/WordRAM.lean`** (Apache-2.0 attributed in
  `TruthMines/Core/NOTICE` and `TruthMines/Core/LICENSE-APACHE`): reusable `BitVec W` minimal
  (`Instr`, `exec`) and standard transdichotomous (`StdInstr`, `execStd`, `IntMatMulProblem`)
  Word-RAM execution semantics.
- **`TriRectangularRank.lean`** & **`KroneckerWordRAM.lean`**: characteristic-free Alder–Strassen /
  Brockett–Dobkin substitution rank lower bounds (`triMatMulTensor_powerRank_one_ge_substitution`),
  3D block-outer-rank Schur/Maclaurin packing balance (`schur_maclaurin_triRect_balance`), and
  exact integer bilinear tensor-power schemes (`ScaledIntMatMulScheme`, `exists_scaledIntMatMulScheme`)
  driving `CubeRootWordRAMSolver.lean`.
- **`MultiEntryInterference.lean`**: foundational shifted-parity affine gate replacement,
  pure-$\mathbb{Z}$ Walsh–Hadamard orthogonality, mixed-difference parity identities, and universal
  finite-field zero-product matrix bound (`card_matMul_eq_zero_le`,
  $\#\{(Z, W) \in M_n(\mathbb{F}_q)^2 : Z W = 0\} \le 2^{2n} q^{n^2 + \lfloor n^2/4 \rfloor}$)
  powering `unrestrictedWorkspace_shiftFree_trace_tradeoff` and
  `obliviousControlAddr_fullStd_lsb_wordOps_lower`, plus positive-characteristic $n^{9/4}$
  asymptotic-rank transfer lemmas.
- **`UniformWordRAMSolver.lean`** & **`ShortWordRAMTimeSpace.lean`**: fixed $37$-instruction
  $O(\log n)$-word cubic `Instr` solver (`uniformCubicMatMulProg`, `SolvedInTime 3`) and fixed
  $131$-instruction linear-word `StdInstr` solver (`uniformQuadraticMatMulProg`), universal
  output-writing lower bound $t \ge n^2 + 1$ (`intMatMul_solvedByStd_steps_ge_sq`), and the
  `BitVec W` `StdInstr` realization (`shortWordRAM_shift_branch_time_space_lower`) of the classical
  read-only-input / write-once-output $T^2 S = \Omega(n^6)$ matrix-multiplication time–space
  trade-off (Abrahamson, *J. Comput. System Sci.* 43(2):269–289, 1991; cf.
  Beame–Kornerup–Whitmeyer, `arXiv:2401.05321`, 2024/2025) paired with workspace tightness
  witnesses in `UnrestrictedWorkspaceAndGateElimination.lean`.
