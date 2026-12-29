# Nonconvexity of the Bistochastic Slice of Hereditary Top-Chern Determinant Positivity

This package (`TruthMines.Results.BistochasticChernPositivityNonconvexity`) resolves an open problem of Suvrit Sra ([`hexagon:2610.00728v1`](https://hexagonmath.org/2610.00728v1), *Weak positivity of Schur forms under decomposable curvature*, October 2026, §1.2 p. 4 and §6.3 p. 24) in the negative by proving that the bistochastic slice `{ H ∈ K_n : H(I_n) = H*(I_n) = I_n }` of hereditary top-Chern determinant positivity (and even its strict uniform interior) is nonconvex for every `n ≥ 32`, and sharpens Sra's nonconvexity theorem for `K_n`, `int K_n`, and its trace-normalized slice (`hexagon:2610.00728v1`, Theorem 4.4 and Corollary 4.5, pp. 17–18) from `n ≥ 9` down to `n ≥ 8` via Dylan Z. Liu's rank-eight compression ([`zenodo:23607592`](https://zenodo.org/records/23607592), October 2026).

## Headline Claims and Mathematical Delta

| Claim in `Statement.lean` | Source Problem | Closest Prior Art | Result Specified Here |
| :--- | :--- | :--- | :--- |
| `Claim.bistochastic_slice_nonconvex` | S. Sra, `hexagon:2610.00728v1` (2026), §1.2 p. 4 and §6.3 p. 24 (Open Problem 2: convexity of the bistochastic slice `{ H ∈ K_n : H(I_n) = H*(I_n) = I_n }`) | Sra Theorem 4.4 (`hexagon:2610.00728v1`, p. 17) decomposed a bistochastic rank-9 counterexample `H_9` into four `K_9` summands that are **not** individually bistochastic, explicitly leaving convexity of the bistochastic slice open (§6.3, p. 24). | **Negative resolution**: for every `n ≥ 32`, there exist four strictly positive, **individually bistochastic** maps `T_0, T_1, T_2, T_3 ∈ K_n` in the strict uniform interior `InStrictHereditaryDetPosClass n` whose convex combination `Tbar` satisfies `Γ_n(Tbar) < 0`. |
| `Claim.hereditary_det_pos_nonconvex_from_eight` | S. Sra, `hexagon:2610.00728v1` (2026), Theorem 4.4 and Corollary 4.5; Y.-H. Du, `arXiv:2610.05931v1` (2026); D. Z. Liu, `zenodo:23607592` (2026) | Sra Theorem 4.4 and Corollary 4.5 (`hexagon:2610.00728v1`, pp. 17–18) established nonconvexity of `K_n`, `int K_n`, and `{ H ∈ K_n : Tr H(I_n) = n }` only for `n ≥ 9`. | **Rank-8 sharpening**: for every `n ≥ 8`, four strictly positive maps `G_0, G_1, G_2, G_3` in `InStrictHereditaryDetPosClass n` with `Tr(G_i(I_n)) = n` have a strictly positive convex combination `Gbar` with `Γ_n(Gbar) < 0`. |

## Module-by-Module Proof Blueprint for `Solution.lean`

All ingredients reduce to finite-dimensional complex matrix algebra, polynomial/multilinear determinant identities, and rational arithmetic over `Mathlib`, `TruthMines.Core.InformationTheory.Quantum`, and `TruthMines.Core.LinearAlgebra.Permanent` (with zero Bessel-integral or variational fixed-point machinery required):

1. **Multilinear Calculus of `gammaInvariant`, Self-Contained `B_4 ∈ K_4` Certificate, and Entanglement-Breaking Addition (`PerturbationCalculus.lean`)**:
   - Prove basic multilinear properties of `gammaInvariant` (`hexagon:2610.00728v1`, §2.1 and §3.1):
     - Reality `(gammaInvariant H).im = 0` for Hermiticity-preserving maps (`H(Xᴴ) = (H X)ᴴ`, in particular every `IsPositiveMap H`), congruence covariance `gammaInvariant (Ad_A ∘ H ∘ Ad_B) = ‖det A‖² * ‖det B‖² * gammaInvariant H` for `A, B ∈ M_n(ℂ)`, and low-rank vanishing (`gammaInvariant H = 0` whenever `H` factors through `M_d(ℂ)` with `d < n`).
     - Self-contained compression certificates for the four building blocks (requiring **no** external `k = 3` Bessel-integral proof of Wan `arXiv:2601.10424v2`):
       - **Decomposable blocks (`Q_9` and `Q_8`)**: `Q_9(S ⊕ Z) = diag(Z, Zᵀ, X + Yᵀ)` is decomposable (`Φ_CP + Ψ_CP ∘ transpose`), every compression `Q_{V, U}` is again decomposable, and `Γ_k(Φ_CP + Ψ_CP ∘ transpose) ≥ 0` holds in every size `k ≥ 1` via Sra's `2k × 2k` skew-adjoint/quaternionic block-determinant Wick identity (`hexagon:2610.00728v1`, Theorem 2.3, pp. 6–8, proved algebraically via finite monomial inner products).
       - **Four-dimensional Breuer–Hall core (`B_4` and its embeddings `C_{i j}`, `C_{i j}^♭`)**: Since `C_{i j}(X) = W_{i j} B_4(W_{i j}ᴴ X W_{i j}) W_{i j}ᴴ` factors through `M_4(ℂ)`, any size-`k` compression `(C_{i j})_{V, U}` vanishes for `k > 4` and reduces by congruence covariance to `(B_4)_{V', U'}` (after QR factorization `W_{i j}ᴴ V = V' R_V`, `W_{i j}ᴴ U = U' R_U`) for `1 ≤ k ≤ 4`:
         - `k = 4`: `Γ_4(B_4) = 24 > 0` (`hexagon:2610.00728v1`, Section C.1, p. 30).
         - `k = 3`: Using the five anticommuting Pauli–Clifford Hermitian involutions `s_1 = X ⊗ I_2, s_2 = Y ⊗ I_2, s_3 = Z ⊗ X, s_4 = Z ⊗ Y, s_5 = Z ⊗ Z` on `ℂ⁴` (`J_4 = i X ⊗ Y = s_2 s_4`), one has `B_4(X) = (1 / 2)(Tr(X) I_4 - ∑_{r=1}^5 Tr(X s_r) s_r)` and `adj(z_0 I_4 + ∑_{r=1}^5 z_r s_r) = (z_0^2 - ∑_{r=1}^5 z_r^2)(z_0 I_4 - ∑_{r=1}^5 z_r s_r)`. For any `4 × 3` isometries `V_3, U_3` with complementary unit vectors `v_4 ⊥ im(V_3)` and `u_4 ⊥ im(U_3)`, `w_v = (v_4ᴴ s_r v_4)_{r=1}^5` and `w_u = (u_4ᴴ s_r u_4)_{r=1}^5` satisfy `‖w_v‖² = ‖w_u‖² = 1` in `ℝ⁵`, and Cramer's rule `det(U_3ᴴ M U_3) = u_4ᴴ adj(M) u_4` yields the exact sum-of-squares identity
           `Γ_3((B_4)_{V_3, U_3}) = 2 (1 - ⟨w_u, w_v⟩) = ‖w_u - w_v‖² ≥ 0`.
         - `k = 2`: Finski's `2 × 2` positivity identity (`J. Lond. Math. Soc.* **106** (2022), Prop. 1.4`: `Γ_2(T) ≥ 0` for every positive `T : M_2(ℂ) → M_2(ℂ)`).
         - `k = 1`: `Γ_1(T) = T(E_{0, 0})_{0, 0} ≥ 0` from `IsPositiveMap T`.
   - Prove the entanglement-breaking addition formula (`hexagon:2610.00728v1`, Proposition 3.1, eq. (3.1), pp. 9–10): for `S(X) = ∑_{a=1}^N (b_aᴴ X b_a) a_a a_aᴴ`, `Γ_n(H + S) = ∑_{|L| ≤ n} det(A_Lᴴ A_L) det(B_Lᴴ B_L) Γ_{n - |L|}(H_{V_L, U_L})`. Consequently:
     - `H ∈ K_n ⟹ H + S ∈ K_n` for every entanglement-breaking `S`; and
     - Adding `ε • Δ_n` (`Δ_n(X) = (Tr(X) / n) • I_n`, `ε > 0`) to any `H ∈ K_n` yields `InStrictHereditaryDetPosClass n ((1 - ε) • H + ε • Δ_n)` for `0 < ε < 1` with uniform lower bound `δ = min_{1 ≤ k ≤ n} k! * (ε / n)^k > 0` (`hexagon:2610.00728v1`, Corollary 4.5, p. 18).

2. **Rank-8 Nonconvexity (`RankEightCore.lean`)**:
   - Define Du's decomposable map `Q_9(S ⊕ Z) = diag(Z, Zᵀ, X + Yᵀ)` and the three embedded `B_4` maps `C_{1 2}, C_{1 3}, C_{2 3}` on `M_9(ℂ)`, together with Liu's `(1, 7)`-coordinate compression `Ψ_{1/4}(Y) = Π P_{1/4}(ι Y ιᴴ) Πᴴ` on `M_8(ℂ)` (`zenodo:23607592`, Proposition 2.1 and Theorem 2.2), splitting `Ψ_{1/4} = Q_8 + (1/4)(C_{1 2}^♭ + C_{1 3}^♭ + C_{2 3}^♭)`.
   - By Step 1, each of `Q_8, C_{1 2}^♭, C_{1 3}^♭, C_{2 3}^♭` lies in `K_8`, while direct `3 × 3` polynomial differentiation (`zenodo:23607592`, Lemma 2.3 and Theorem 2.2) gives `Γ_8(Ψ_{1/4}) = -80 * (1/4)^3 = -5/4 < 0`.
   - Normalize traces (`Tr Q_8(I_8) = 10`, `Tr C_{1 2}^♭(I_8) = Tr C_{1 3}^♭(I_8) = 6`, `Tr C_{2 3}^♭(I_8) = 8`) to `G_0^{(0)} = (4/5) Q_8`, `G_1^{(0)} = (4/3) C_{1 2}^♭`, `G_2^{(0)} = (4/3) C_{1 3}^♭`, `G_3^{(0)} = C_{2 3}^♭` (`Tr G_i^{(0)}(I_8) = 8`) with convex weights `w = ![2/3, 1/10, 1/10, 2/15]`, whose convex combination `(8/15) Ψ_{1/4}` satisfies `Γ_8 = -(8/15)^8 * (5/4) < 0`.
   - Pad from `8` to any `n ≥ 8` by `⊕ diag(W_{n - 8})` (`hexagon:2610.00728v1`, Proposition 3.7, preserving `Tr(·(I_n)) = n`, `K_n` membership, and `Γ_n = Γ_8 < 0`) and apply `(1 - ε)(·) + ε Δ_n` (`Tr Δ_n(I_n) = n`) for sufficiently small `ε > 0` to prove `Claim.hereditary_det_pos_nonconvex_from_eight`.

3. **Bistochastic-Slice Nonconvexity for `n ≥ 32` (`BistochasticCompletion.lean`, `Solution.lean`)**:
   - On `M_9(ℂ)`, set `Ã_0 = (1/2) Q_9 ∈ Dec_9 ⊆ K_9` (`D_0 = Ã_0(I_9) = Ã_0*(I_9) = diag((1/2) I_6, I_3) ⪯ I_9`, deficit trace `d_0 = 3`) and `Ã_{i j} = (1/2) C_{i j} ∈ K_9` (`D_{i j} = Ã_{i j}(I_9) = Ã_{i j}*(I_9) = P_{E_{i j}} ⪯ I_9`, deficit trace `d_{i j} = 5`).
   - At `m = 23` (`9 + m = 32`), define on `M_{32}(ℂ)` for each `r ∈ {0, 12, 13, 23}`:
     `T̂_r(Y_9 ⊕ U_{23}) = (Ã_r(Y_9) + (Tr(U_{23}) / 23) • (I_9 - D_r)) ⊕ ((Tr((I_9 - D_r) Y_9) / 23) • I_{23} + (1 - d_r / 23) • diag(U_{23}))`.
   - Since `I_9 - D_r ⪰ 0` and `1 - d_r / 23 ≥ 18 / 23 > 0`, the added coupling is entanglement-breaking (`∈ EB_{32}`), so `T̂_r ∈ K_{32}` by Step 1, and direct identity/trace evaluation shows `IsBistochasticMap T̂_r` for each `r`.
   - Take weights `w = ![1/2, 1/6, 1/6, 1/6]` (`d_avg = 4`, `1 - d_avg / 23 = 19 / 23`). By block-diagonal differentiation `det(∂_{Y_9 ⊕ U_{23}}) = det(∂_{Y_9}) ∏_{j=1}^{23} ∂_{u_{j j}}`,
     `Γ_{32}(∑_i w_i T̂_i) = ∑_{k=0}^9 (23! / (23 - k)!) * (1 / 23)^(2 k) * (19 / 23)^(23 - k) * M_k^{(1/2)}`,
     where the ten `3 × 3` rational moments `M_0^{(1/2)}, ..., M_9^{(1/2)}` evaluate to
     `(-1/4608, 655/221184, 871/49152, 353779/5308416, 5805025/31850496, 21278125/56623104, 442578125/764411904, 970703125/1528823808, 341796875/764411904, 8544921875/55037657088)`,
     giving `Γ_{32} = -650462866437614725560354567681234749512009 / 11573550278064208986281322273011777932318953701376 < 0` (by `norm_num`).
   - Pad from `32` to any `n ≥ 32` by `⊕ diag(W_{n - 32})` (preserving `IsBistochasticMap`, `K_n`, and `Γ_n = Γ_{32} < 0`) and apply `(1 - ε)(·) + ε Δ_n` (`Δ_n` bistochastic and entanglement-breaking) for sufficiently small `ε > 0` to obtain `Claim.bistochastic_slice_nonconvex`.
   - Export `public theorem bistochastic_slice_nonconvex : Claim.bistochastic_slice_nonconvex` and `public theorem hereditary_det_pos_nonconvex_from_eight : Claim.hereditary_det_pos_nonconvex_from_eight` in `Solution.lean`.
