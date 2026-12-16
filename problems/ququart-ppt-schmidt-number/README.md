Status: open

# Qutrit-Ququart PPT Schmidt Number (Yang-Leung-Tang Question 3.9)

## External Problem
- **Source:** Y. Yang, D. H. Leung, and W.-S. Tang, "All 2-positive linear maps from $M_3(\mathbb{C})$ to $M_3(\mathbb{C})$ are decomposable," *Linear Algebra and its Applications* **503** (2016), 233-247 (`arXiv:1603.03534`), Question 3.9; highlighted as open in G. Singh (`arXiv:2612.20617`, Section VI).
- **Question:** Does there exist a $3 \otimes 4$ PPT state of Schmidt number $3$ (equivalently, an indecomposable $2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$)?
- **Target Resolution:** Negative answer ($M_{\mathrm{PPT}}(3, 4) = 2$): every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, and every $3 \otimes 4$ PPT state has Schmidt number at most $2$.
- **Active PR:** Draft PR #434 (`ququart-ppt-schmidt-number`, commit `6caf24afdc`).

## Current Verified Progress
1. **Machine-Checked Counterexample Refuting Unrestricted `2 ⊗ 4` Schur-Graph Conjecture $(\mathcal{S}_8)$ (`Lean`, `PPTCompatibleSchurAndCounterexample`, commit `6caf24afdc`, `0 sorry`):**
   - Proved `isPPT_singhTwoByFourState` and `not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample` (`Lean`, `0 sorry`): Singh's birank-$(5, 5)$ `2 ⊗ 4` `IsPPT` Hankel state `singhTwoByFourState` (`G(3) = diag(1, 1, 1, 9, 81) + 3(E_{0,4} + E_{4,0})`) fails to dilate into `InSchmidtCone 2` under the explicit rational `3`-term monomial coupling `monomialCounterexampleCoupling` (`a = 5/4`, `b = 1`, `g = 8`).
   - Deduced `not_forall_isPPT_twoByFour_schurGraphDilate_inSchmidtCone_two` and `exists_inAliceKernelDualCone_not_decomposable` (`Lean`, `0 sorry`), refuting the unrestricted `2 ⊗ 4` Schur-graph dilation hypothesis underlying all prior unrestricted reductions (`TwoByFourSchurReduction`, `denseLowMorse`, and unrestricted `InAliceKernelDualCone` decomposability).
2. **Exact `3 ⊗ 4 → 2 ⊗ 4` PPT-Compatible Schur-Graph Reduction & `12`-Equation Bob-PT Kernel Syzygy (`Lean`, `PPTCompatibleSchurAndCounterexample` + `Main`, commit `6caf24afdc`, `0 sorry`):**
   - Proved `exists_pptCompat_schurGraphDilate_decomposition` and `qutritQuquartQuestion39_pptCompatibleSchur_reduction` (`Lean`, `0 sorry`): every `3 ⊗ 4` `IsPPT` operator decomposes as `schurGraphDilate D tau + aliceLastCorner34 Delta` with `IsPPT tau`, `Delta >= 0` (`InSchmidtCone 2`), and `IsPPTCompatSchurCoupling D tau`, repairing the `3 ⊗ 4 → 2 ⊗ 4` reduction to quantify strictly over PPT-compatible couplings.
   - Proved `factorCoupling_syzygy_of_isPPTCompatSchurCoupling` (`Lean`, `0 sorry`): whenever `tau = F G F^H` and `IsPPTCompatSchurCoupling D tau`, every `k = (conj p, conj q) in ker(tau^{T_B})` imposes `F_0 (G M^H p) + F_1 (G M^H q) = 0` on `M = factorCouplingMatrix D F`, cutting `M` on birank-$(5, 5)$ Hankel states from `20` down to `8` complex dimensions (isomorphic to boundary columns `(M e_0, M e_4)`, with `t = 0` forming the commutative weighted cyclic shift algebra `s_3 I_4 + s_0 Z + 3 s_1 Z^2 + 9 s_2 Z^3`, `Z^4 = (1/243) I_4`, verified by `argument` + `computation`), and proved `not_isPPTCompatSchurCoupling_monomialCounterexample` (`Lean`, `0 sorry`).
   - Verified (`computation`) via column-generation NNLS (`residual = 0.000e+00`) and `10`-restart adversarial minimax on `{x_0 = 0} U {x_4 = 0}` (`max <= -0.951386 < 0`) that restricting `D` to the `3 ⊗ 4` PPT-compatible subspace restores `InSchmidtCone 2 (schurGraphDilate D tau)` across tested Singh `(5, 5)`, Singh `(5, 6)`, Horodecki `(5, 5)`, and Co-Hankel `(6, 5)` states.
3. **Prior Verified Infrastructure (`Lean`, `0 sorry`):**
   - `AlicePullbackConeAndCommonKernel` (two-way `InSchurPullbackCone` equivalence and direct `3 ⊗ 4` Lee common-kernel settlement via Binet-Cauchy 3D cross-product completion), `BordigaPolynomialAndAlicePencil` (global polynomial Bordiga parametrization and moment-root settlement), `FixedRangeDescentAndHyperplaneCurve`, `LowMorseAndCoHankelReduction`, `HankelExtremalReduction`, and `WoronowiczAndQutritDecomposability`.

## Validated Dead Ends & Obstructions (Do Not Repeat)
- **Unrestricted `2 ⊗ 4` Schur-Graph Conjecture $(\mathcal{S}_8)$ Is False (`Lean`, `0 sorry`):** Disproved unconditionally by `not_forall_isPPT_twoByFour_schurGraphDilate_inSchmidtCone_two` and `exists_inAliceKernelDualCone_not_decomposable`; any proof of Question 3.9 via `2 ⊗ 4` Schur-graph dilation **must** use `IsPPTCompatSchurCoupling D tau` (such as `factorCoupling_syzygy_of_isPPTCompatSchurCoupling`).
- **Pure Cohomological / Degree Proofs of Direct $3 \otimes 4$ Off-Diagonal Common-Kernel Existence Fail (`argument` + `computation`):** $w_{12} = 0$, $c_6 = 0$, twisted Euler parity is even (`0 mod 2`), and $c_7 = 0$.

## Next Step
- Use the `8`-dimensional Bob-PT kernel syzygy `factorCoupling_syzygy_of_isPPTCompatSchurCoupling` (`F_0 (G M^H p) + F_1 (G M^H q) = 0`) to prove `InSchmidtCone 2 (schurGraphDilate D tau)` for all `IsPPTCompatSchurCoupling D tau` in Lean 4 (`0 sorry`), then prune non-load-bearing exploratory modules and promote PR #434 to Ready.
