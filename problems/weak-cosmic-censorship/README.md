Status: open
Approach: Lean + computation + argument — full 3+1D machine-checked negative resolution of Shlapentokh-Rothman Question 1 (Commun. Math. Phys. 401 (2023), 2269-2325, Section 1.3; arXiv:2205.11715v2) on branch fg-question1-disproof, remediating all adjudication items from closed PR #578.

Progress (commit 8e1e1cf059 on fg-question1-disproof, BUILD_OK=0):
- [Lean] Compiled and verified (0 errors, 0 warnings, standard axioms [propext, Classical.choice, Quot.sound]) 5 core modules pushed to fork/fg-question1-disproof: AzimuthalPullback.lean, VDNSeedModel.lean, DoubleNullGaugeAndData.lean, SphereSO3Calculus.lean, and LinearizedDoubleNullIdentities.lean (5,926 lines, full 3+1D non-axisymmetric double-null linearized Ricci identities on UnitRadiusDoubleConeSlice).
- [Lean] Implemented Parts 1-2 of IncomingConeVanishing.lean (~1,300 lines): arbitrary-order C^k(W_1) norm algebra (BoundedCkWithinOnUnitSlice, BoundedCkWithinRec Leibniz product and reciprocal bounds, W_1 compactness), 0-homogeneous radial ray constancy, non-perturbative eikonal tangent representation of dnQvv, and universal C^7(W_1) / C^5(W_1) O(B^2) quadratic bounds on dnQvv R and linearizedRicciWithin R.
- [computation + argument] Verified in SymPy the complete coordinate-free tensor proof of non-perturbative IncomingNullCone 1-jet vanishing (R = 0 and partial^W R = 0 on IncomingNullCone via the exact identity sum_a L_-(x)_a preChristoffel(K_g)_{delta a gamma} = (1/2)(dv_gamma B_delta - dv_delta B_gamma) and (Ric(g) - DRic(K_g))|_{IncomingNullCone} = (1/4) tr((eta M)^2) dv otimes dv).

Next steps:
1. Finish IncomingConeVanishing.lean Part 3 (non-perturbative IncomingNullCone 1-jet vanishing and OutgoingNullCone shift vanishing).
2. Implement DoubleNullPersistence.lean: 1D Hardy/Poincare inequalities, full 3+1D L^2(W_1) O((C_0 |eps|)^4) persistence cascade, 3D Monge-patch L^2-C^7 interpolation (|eps|^{27/17} << |eps|^{3/2}), and final theorem shlapentokhRothman_question1_negative via biConeVDNLinearFiniteEpsObstruction.
3. Cap peak RSS of LinearizedDoubleNullIdentities.lean (< 4.5 GiB for 7 GiB CI), strip unused 1D 32/99 declarations, align docstrings/README, pass all submission gates, and open Ready PR.
