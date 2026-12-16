Status: open

# Qutrit-Ququart PPT Schmidt Number (Yang-Leung-Tang Question 3.9)

## External Problem
- **Source:** Y. Yang, D. H. Leung, and W.-S. Tang, "All 2-positive linear maps from $M_3(\mathbb{C})$ to $M_3(\mathbb{C})$ are decomposable," *Linear Algebra and its Applications* **503** (2016), 233-247 (`arXiv:1603.03534`), Question 3.9; highlighted as open in G. Singh (`arXiv:2612.20617`, Section VI).
- **Question:** Does there exist a $3 \otimes 4$ PPT state of Schmidt number $3$ (equivalently, an indecomposable $2$-positive linear map $\Phi : M_3(\mathbb{C}) \to M_4(\mathbb{C})$)?
- **Target Resolution:** Negative answer ($M_{\mathrm{PPT}}(3, 4) = 2$): every $2$-positive linear map $M_3(\mathbb{C}) \to M_4(\mathbb{C})$ is decomposable, and every $3 \otimes 4$ PPT state has Schmidt number at most $2$.
- **Active PR:** Draft PR #434 (`ququart-ppt-schmidt-number`, commit `74d44bc567`).

## Current Verified Progress
1. **Machine-Checked Counterexample Refuting Unrestricted `2 ⊗ 4` Schur-Graph Conjecture $(\mathcal{S}_8)$ (`Lean`, `PPTCompatibleSchurAndCounterexample`, commit `6caf24afdc`, `0 sorry`):**
   - Proved `isPPT_singhTwoByFourState` and `not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample` (`Lean`, `0 sorry`): Singh's birank-$(5, 5)$ `2 ⊗ 4` `IsPPT` Hankel state `singhTwoByFourState` (`G(3) = diag(1, 1, 1, 9, 81) + 3(E_{0,4} + E_{4,0})`) fails to dilate into `InSchmidtCone 2` under the explicit rational `3`-term monomial coupling `monomialCounterexampleCoupling` (`a = 5/4`, `b = 1`, `g = 8`).
   - Deduced `not_forall_isPPT_twoByFour_schurGraphDilate_inSchmidtCone_two` and `exists_inAliceKernelDualCone_not_decomposable` (`Lean`, `0 sorry`), refuting the unrestricted `2 ⊗ 4` Schur-graph dilation hypothesis underlying all prior unrestricted reductions (`TwoByFourSchurReduction`, `denseLowMorse`, and unrestricted `InAliceKernelDualCone` decomposability).
2. **Exact `3 ⊗ 4 → 2 ⊗ 4` PPT-Compatible Schur-Graph Reduction & `12`-Equation Bob-PT Kernel Syzygy (`Lean`, `PPTCompatibleSchurAndCounterexample` + `Main`, commit `6caf24afdc`, `0 sorry`):**
   - Proved `exists_pptCompat_schurGraphDilate_decomposition` and `qutritQuquartQuestion39_pptCompatibleSchur_reduction` (`Lean`, `0 sorry`): every `3 ⊗ 4` `IsPPT` operator decomposes as `schurGraphDilate D tau + aliceLastCorner34 Delta` with `IsPPT tau`, `Delta >= 0` (`InSchmidtCone 2`), and `IsPPTCompatSchurCoupling D tau`.
   - Proved `factorCoupling_syzygy_of_isPPTCompatSchurCoupling` (`Lean`, `0 sorry`): whenever `tau = F G F^H` and `IsPPTCompatSchurCoupling D tau`, every `k = (conj p, conj q) in ker(tau^{T_B})` imposes `F_0 (G M^H p) + F_1 (G M^H q) = 0` on `M = factorCouplingMatrix D F`, cutting `M` on birank-$(5, 5)$ Hankel states from `20` down to `8` complex dimensions.
   - Verified (`computation`) via column-generation NNLS (`residual = 0.000e+00`) on `10/10` random couplings `M ∈ M_PPT` for Singh's birank-$(5, 5)$ state that `schurGraphDilate D tau` lies in `InSchmidtCone 2` (and `G - 0.5 I_5` remains inside the pullback cone).
3. **Full-Rank Perturbation Refuting Unrestricted-Rank `IsPPTCompatSchurCoupling` Reduction (`Lean`, `PPTCompatibleSchurAndCounterexample`, commit `74d44bc567`, `0 sorry`):**
   - Proved `not_forall_isPPTCompat_twoByFour_schurGraphDilate_inSchmidtCone_two` (`Lean`, `0 sorry`): for small `ε > 0`, `τ_ε = singhTwoByFourState + ε • 1` is `IsPPT`, entangled (`¬ IsSeparable τ_ε`), and full-rank `(8, 8)` (`¬ HasOperatorRankAtMost 4 τ_ε` and `¬ HasOperatorRankAtMost 4 (partialTransposeB τ_ε)`), and satisfies `IsPPTCompatSchurCoupling monomialCounterexampleCoupling τ_ε` (via `Δ = R • 1`, proved in `isPPTCompatSchurCoupling_of_strictPosPT`), yet `schurGraphDilate monomialCounterexampleCoupling τ_ε ∉ InSchmidtCone 2`.
4. **Prior Verified Infrastructure (`Lean`, `0 sorry`):**
   - `AlicePullbackConeAndCommonKernel` (two-way `InSchurPullbackCone` equivalence and direct `3 ⊗ 4` Lee common-kernel settlement via Binet-Cauchy 3D cross-product completion), `BordigaPolynomialAndAlicePencil` (global polynomial Bordiga parametrization and moment-root settlement), `FixedRangeDescentAndHyperplaneCurve`, `LowMorseAndCoHankelReduction`, `HankelExtremalReduction`, and `WoronowiczAndQutritDecomposability`.

## Validated Dead Ends & Obstructions (Do Not Repeat)
- **Unrestricted `2 ⊗ 4` Schur-Graph Conjecture $(\mathcal{S}_8)$ Is False (`Lean`, `0 sorry`):** Disproved unconditionally by `not_forall_isPPT_twoByFour_schurGraphDilate_inSchmidtCone_two` and `exists_inAliceKernelDualCone_not_decomposable`.
- **Unrestricted-Rank `IsPPTCompatSchurCoupling` `2 ⊗ 4` Schur-Graph Reduction Is False (`Lean`, `0 sorry`):** Disproved unconditionally by `not_forall_isPPTCompat_twoByFour_schurGraphDilate_inSchmidtCone_two`; dropping `aliceLastCorner34 Δ` cannot work for general `2 ⊗ 4` `IsPPT` states of rank `> 4` (even with `IsPPTCompatSchurCoupling D τ`) because `τ_ε = singhTwoByFourState + ε • 1` has trivial `ker(τ_ε^{T_B})`.
- **`offDiagBlock` Common-Kernel Existence Fails (`computation`):** Both `schurGraphDilate D τ` (`M ∈ M_PPT`, best BFGS loss `0.000685 > 0`) and completed `3 ⊗ 4` PPT states `ρ_ppt` (best BFGS loss `0.000481 > 0`) fail `AlicePullbackConeAndCommonKernel.inSchmidtCone_two_fin3_fin4_of_offDiagBlock_common_kernel`.
- **Pure Cohomological / Degree Proofs of Direct $3 \otimes 4$ Off-Diagonal Common-Kernel Existence Fail (`argument` + `computation`):** $w_{12} = 0$, $c_6 = 0$, twisted Euler parity is even (`0 mod 2`), and $c_7 = 0$.

## Next Step
- Because unrestricted-rank `IsPPTCompatSchurCoupling` `2 ⊗ 4` Schur-graph reduction is now refuted in Lean (`0 sorry`), pivot to one of the remaining viable routes:
  1. **Rank-restricted / extremal `2 ⊗ 4` reduction:** Add an extremal / kernel-nondegeneracy hypothesis (e.g., `birank(τ) ≤ (5, 5)` or `ker(τ^{T_B}) ≠ 0`) to `qutritQuquartQuestion39_pptCompatibleSchur_reduction` via `3 ⊗ 4` product-vector peel-off, and settle `InSchmidtCone 2 (schurGraphDilate D τ)` using `factorCoupling_syzygy_of_isPPTCompatSchurCoupling`; OR
  2. **Swapped `3 ⊗ 3` `I_3`-Schur-lift or direct `3 ⊗ 4` extremal birank:** Attack `qutritQuquartSN3_iff_exists_swapped_qutrit_identity_schurLift` or direct `3 ⊗ 4` states keeping `aliceLastCorner34 Δ`; OR
  3. **Counterexample search:** Run targeted SDP / column-generation search for a `3 ⊗ 4` PPT state of Schmidt number `3`.
