# Kovačević's maximum entropy conjecture

Status: parked

For independent variables X₁,…,Xₙ taking values in {0,…,r}, prove or refute H(ΣXᵢ) ≤ ln(exp(hₙ)+(r−1)exp(hₙ₋₁)), where hₖ is entropy in nats of Bin(k,1/2). See [Kovačević (2021)](https://arxiv.org/abs/2008.01138) for two summands and [Kovačević (2026)](https://arxiv.org/abs/2605.11831) for the ternary alphabet. [Schubr (preprint, ed. 12)](https://doi.org/10.5281/zenodo.25109348) claims all n for 4 to 6 symbols (using interval covers at r=5, n∈{3,4}) and large-n thresholds (n≥50 for r=6, n≥1604 for r=7). An [online argument](https://github.com/mxym/math/tree/main/research/kovacevic-symmetric-sums) covers all but one input symmetric. The three-summand case n=3 remains open for all r≥6 (and without computer interval covers at r=5), and its r→∞ limit is the n=3 case of the asymmetric continuous bounded-sum conjecture of Shamai–Verdú and [Ordentlich (2006)](https://doi.org/10.1109/TIT.2006.872858): h(Y₁+Y₂+Y₃) ≤ (3/2) ln 2 for independent Y₁,Y₂,Y₃ ∈ [0,1].

## Target

Seek an all-alphabet argument without marginal symmetry, starting at n=3 for all r≥1 (and its continuous [0,1] limit). Investigate bounds on the sum law by tilted comparison with the extremal two-binomial mixture, taking advantage of independence across summands.

## Exact tilted-Gibbs reduction at n=3

Write S = X₁+X₂+X₃ = rK + J with J = S mod r ∈ {0,…,r−1}, K = floor(S/r), and pⱼ = Pr(J=j).

Argument. Mean-tilted Gibbs comparison on each residue class gives sharp quadratic-variance entropy bounds:
- For any Y ∈ {0,1,2} with c = E[Y]−1, tilting (1/4, 1/2, 1/4) by exp(λc(k−1)) at λ = 2 ln 2 and using ln cosh(u) ≤ u²/2 yields
  H(Y) ≤ h₂ + (ln 2)(Var(Y) − 1/2) − (ln 2)(1 − ln 2)c².
- For any Y ∈ {0,1,2,3} with c₀ = E[Y]−3/2, tilting Bin(3,1/2) by exp(λc₀(k−3/2)) at λ = 4/3 and using ln cosh(u) ≤ u²/2 yields (since (ln 3)/2 < 2/3)
  H(Y) ≤ h₃ + ((ln 3)/2)(Var(Y) − 3/4) − (2/3 − (ln 3)/2)c₀².

Summing over J = 0,…,r−1 and comparing J against J* ∝ (exp(h₃), exp(h₂),…,exp(h₂)) gives
  H(S) ≤ ln(exp(h₃) + (r−1)exp(h₂)) + Δ_var − (2/3 − (ln 3)/2)p₀ c₀² − (ln 2)(1 − ln 2) Σ_{j=1}^{r−1} pⱼ cⱼ² − D_KL(J || J*),
where
  Δ_var := ((ln 3)/2) p₀ (Var(K|J=0) − 3/4) + (ln 2) Σ_{j=1}^{r−1} pⱼ (Var(K|J=j) − 1/2).
Thus Δ_var ≤ 0 implies the stronger conditional-entropy bound H(K|J) ≤ p₀ h₃ + (1−p₀) h₂ and hence Kovačević's conjecture for n=3 and all r≥1. In the continuous density limit (Y₁,Y₂,Y₃ ∈ (0,1) independent with g = f₁*f₂*f₃, a(u)=g(u), b(u)=g(1+u), c(u)=g(2+u)), the same Lemma on {0,1,2} reduces Shamai–Verdú–Ordentlich at n=3 to
  ∫₀¹ (4 a(u) c(u) − b(u)² − (a(u) − c(u))²) / (2(a(u) + b(u) + c(u))) du ≤ 0.

Argument. For any {0,1,2}-law with unnormalized weights (A,B,C) and sum p=A+B+C,
  p² (Var(K) − 1/2) = −(1/2)(A − C)² − (1/2)(B² − 4AC),
  p² (Var(K) + (1/2)(E[K] − 1)² − 1/2) = −(1/2)(B² − 4AC).
For n=2 on J₂=0, B ≥ P₁(0)P₂(r) + P₁(r)P₂(0) ≥ 2√(AC), proving Var(K₂|J₂=0) ≤ 1/2 − (1/2)(E[K₂|J₂=0]−1)² directly and also closing Δ_var ≤ 0 pointwise on every residue at n=3 whenever at least one marginal is supported on {0,r}.

Argument. Setting Yᵢ = Xᵢ/r ∈ [0,1] and Y = Y₁+Y₂+Y₃, the law of total variance gives for all n≥1:
  E[Var(K|J)] = Σ_{i=1}^n Var(Yᵢ) − Var(E[Y | {Y}]),
so V₁ := p₀(Var(K|0)−3/4) + Σ_{j=1}^{r−1} pⱼ(Var(K|j)−1/2) ≤ 0 at n=3 is equivalent to the r-free inequality
  Σ_{i=1}^3 E[Yᵢ(1−Yᵢ)] + Σ_{i=1}^3 (E[Yᵢ] − 1/2)² + Var(E[Y | {Y}]) ≥ (1/4) Pr({Y} ≠ 0)
for arbitrary independent Y₁,Y₂,Y₃ ∈ [0,1]. At n=3, Δ_var = 0 and V_α = 0 hold identically along the entire (r−1)-dimensional manifold where two marginals equal (1/2)(δ₀ + δᵣ) and the third satisfies P₁(0) = P₁(r) with arbitrary interior weights P₁(1),…,P₁(r−1).

Computation. Across 1,500+ L-BFGS maximizations (r ∈ {2,3,4,5,6,8,12}) and 60,000 random sparse 2/3/4-atom trials (r ∈ {10,30,100}), max Δ_var = 0 with zero positive values, and V_α := α p₀(Var(K|0)−3/4) + Σ_{j=1}^{r−1} pⱼ(Var(K|j)−1/2) ≤ 0 holds for all tested α ∈ [0.001, 5.0] (in particular at rational α = 1/2 and α = 1, whose convex combination gives α* = (ln 3)/(2 ln 2) ≈ 0.79248). Similarly, E[Var(K|J)] ≤ (n−1+Pr(J=0))/4 had no counterexample in 40 gradient-based maximizations per pair (n,r) at (2,3),(3,3),(3,5),(3,10),(4,7),(4,10),(5,12),(8,15),(10,32).

## Ruled-out proof routes and obstructions

Computation, exact rationals. Bounding only the nonzero residue classes by 1/2 fails even on average: for n=3, r=6, independent laws proportional to
    (5052,0,0,0,0,3003,1945)
    (4188,0,0,1553,0,0,4260)
    (1420,2037,1634,0,0,1238,3671)
give Σ_{j=1}^5 pⱼ(Var(K|j)−1/2) ≈ +0.00001705 > 0 (remaining positive after subtracting 0.45 Σ_{j=1}^5 pⱼ(E[K|j]−1)²), whereas p₀(Var(K|0)−3/4) ≈ −0.055375 makes V₁ ≈ −0.055358 and Δ_var ≈ −0.030406 < 0. Conversely, bounding J=0 alone fails: at n=3, r=3, X₁,X₂,X₃ ~ (1/2)(δ₁+δ₃) gives p₀ = 1/4, Var(K|0) = 1 > 3/4, p₀(Var(K|0)−3/4) = +1/16, compensated by Σ_{j=1}^2 pⱼ(Var(K|j)−1/2) = −3/8. Both J=0 and J≠0 must be coupled.

Computation and argument. The following eight relaxations of Δ_var ≤ 0 at n=3 are ruled out:
1. Untited score E[-G(S/r)] ≤ 0 (fails at Xᵢ ≡ 0, value +(3/4) ln 3).
2. Single global exponential tilt Q_β(s) ∝ exp(β s/r) Q(s) without residue matching (Computation: fails at r=10 with +0.02816 and r=30 with +0.06173).
3. Residue-matched single global carry tilt exp(β(K − mⱼ)) even retaining −D_KL(J || J*) (Computation: L-BFGS finds +0.00938 at r=6 and +0.02589 at r=10).
4. Cauchy–Schwarz lower bounds on Var(E[Y | {Y}]) projecting onto any fixed finite-dimensional subspace such as span{1, 1_{{Y}=0}, {Y}−1/2} (Computation: fails at r=15 by −0.03445 on multi-scale 2-atom laws near P₁=(1/2)(δ₂+δ₁₅), P₂=(1/2)(δ₁+δ₁₄), P₃=(1/2)(δ₀+δ₁₅), where E[Y|J] oscillates non-monotonically across J∈{1,3,14}).
5. Any 1-homogeneous concave per-residue upper bound Termⱼ(aⱼ,bⱼ,cⱼ) ≤ Ψ(aⱼ,bⱼ,cⱼ) summed over j∈{1,…,r−1} (Argument: Jensen reduces Σ Ψ(aⱼ,bⱼ,cⱼ) to single-bucket pooling (Σaⱼ, Σbⱼ, Σcⱼ), which fails by +0.01107 at r=10 even with KL; dropping negative terms via max(0, √(aⱼcⱼ)−bⱼ/2) overshoots by +0.07514 at r=6).
6. Marginal symmetrization and endpoint-only symmetrization: symmetrizing each input Pᵢ ↦ (Pᵢ + P̄ᵢ)/2 can reduce H(X₁+X₂) (Computation: law proportional to (312,4233,5451,4) and its reflection lose ~0.0014 nats, and smoothing onto [0,1] likewise refutes Ordentlich's auxiliary sign-symmetrization conjecture), while balancing only endpoints θᵢ ↦ 1/2 is non-monotone for Δ_var (fails on 1,910 / 30,000 random trials).
7. One-step replacement of a marginal by B* = (1/2)(δ₀+δᵣ): fails both for H(S₃) ≤ max_k H(S_{−k}+B*) (−0.3089 nats at r=20) and for V_α(P₁,P₂,P₃) ≤ max_{i<j} V_α(Pᵢ,Pⱼ,B*) (+0.0208 at r=3); arbitrary non-factored pair laws Q*P₃ also fail (+0.591 at r=3).
8. Pure gradient-ascent uniqueness on V₁: although multiconcave in (P₁,P₂,P₃), V₁ has strict negative local maxima on the simplex product (−0.0604 at r=5, −0.0799 at r=8).


## Additional prior-art audit and structural reductions

Prior-art audit (checked December 17, 2026). [Anonymous, bounded-sum-entropy v1.2 (Dec 12, 2026)](https://github.com/LH-03/bounded-sum-entropy) formalizes in Lean 4 the large-n regime n ≥ C r⁸ (Theorem 1.1), an O(n^(-41/40)) uniform excess bound (Theorem 1.2), and the exact minimum collision probability for all n,r ≥ 2 without symmetry (Theorem 1.3), and proves in prose the uniform-residue conditional variance bound E[Var(K|J)] ≤ (n−1+1/r)/4 (Proposition 3.3), the short-alphabet equivalence C_n = h_{n-1} iff N_{n,r} = ln r + h_{n-1} for all r ≥ 2 (Proposition 8.2), and C_n = h_{n-1} at n ∈ {3,4} only when {T} is uniform on [0,1) (Proposition 8.3), plus interval-cover certificates at (n,r) ∈ {(3,3),(3,4),(3,5),(4,3)}. Unrestricted Kovačević at n=3 for r ≥ 6 and unrestricted continuous Shamai–Verdú–Ordentlich at n ∈ {3,4} remain explicitly open. Avoid duplicating Theorems 1.1–1.3 or uniform-residue bounds.

Argument and computation (interior-endpoint Schur-complement reduction). Decompose each independent Y_i ∈ [0,1] as Y_i = B_i + U_i with U_i = {Y_i} ∈ [0,1), I_i = 1_{U_i > 0}, t_i = Pr(U_i > 0), and conditional endpoint coin B_i | (U_i = 0) ~ Bern(1/2 + β_i). With U_sum = {Σ U_i}, C(U) = floor(Σ U_i), and Z(U) = C(U) − (1/2) Σ I_i, total variance from U = (U_1,…,U_n) down to U_sum gives the exact quadratic identity in β = (β_1,…,β_n):
  E[Var(K | U_sum)] − (n − 1 + Pr(U_sum = 0))/4 = const(U) − 2 lin(U)^T β − β^T A(U) β,
where A(U) = diag(1 − t) − E[Cov(I, I | U_sum)] ⪰ diag((1 − t)²) ⪰ 0. Computation (BFGS maximization over interior laws at (n,r) ∈ {(2,4),(3,3),(3,4),(3,6),(4,3),(4,4)}): even the unconstrained real supremum sup_{β ∈ R^n} = const(U) + lin(U)^T A(U)^+ lin(U) satisfies ≤ 0 everywhere (global maximum 0). Also, proving E[Var(floor(T) | {T})] ≤ (n−1)/4 for Pr(T ∈ Z)=0 at n ∈ {3,4} suffices via the quadratic-Gibbs bound on {0,1,2} and {0,1,2,3} to settle unrestricted Shamai–Verdú–Ordentlich at both n=3 and n=4.

Argument and computation (finite-z unit-circle cyclic-convolution L¹ lower bound). Write F(t) = Π_{m=1}^n f_m(t) = Σ_{j=0}^{r-1} t^j A_j(t^r) and Q_j^(m)(z) = E[exp(i z X_m / r) 1_{X_m ≡ j (mod r)}]. Then Q^(S)(z) is the Z/rZ cyclic convolution Q^(1)(z) * ⋯ * Q^(n)(z), |Q_j^(S)(z)| = |A_j(e^{iz})|, and Taylor expansion at z = 0 gives
  Σ_{j=0}^{r-1} |A_j(e^{iz})| = 1 − (z²/2) E[Var(K | J)] + O(z⁴).
Computation (BFGS global minimizations across (n,r) ∈ {(2,3),(3,3),(3,5),(3,8),(4,3),(4,5),(5,4)} and z ∈ (0, π)): the finite-z inequality
  Σ_{j=0}^{r-1} |A_j(e^{iz})| ≥ (cos(z/2))^(n−1) (1 − A_0(1) + A_0(1) cos(z/2))
holds globally on [0, π] with minimum 0.

Argument and computation (additional ruled-out shortcuts):
9. Unconditional quotient variance Var(floor(T)) ≤ (n−1)/4 fails at n=3 even when Pr(T ∈ Z)=0 (Computation: max(Var(K) − 1/2) ≈ +0.05655 at r=10 near Y_1 ~ 0.357 δ_0 + 0.643 δ_{0.7}, Y_2 ~ 0.357 δ_0 + 0.643 δ_{0.8}, Y_3 ~ 0.357 δ_0 + 0.643 δ_{0.9}, where K=0,1,2 occupy disjoint residues).
10. One-step induction E[Var(K_n | U_n)] − E[Var(K_{n-1} | U_{n-1})] ≤ (1 + p_{0,n} − p_{0,n-1})/4 fails both with endpoints (+0.0405 at n=2, r=3) and for continuous densities (+0.1905 at n=3), because adding Y_n converts inter-residue variance Var(E[K_{n-1} | U_{n-1}]) into intra-residue variance.
11. Reflection symmetrization P_m ↦ (P_m + P̄_m)/2 is non-monotone for E[Var(K|J)] itself (Computation: decreases E[Var(K|J)] on 40/5000 random trials at n=2, r=3 and 1/5000 at n=3, r=3) because Parseval weights rows by r w_j² rather than w_j.
12. Global L¹ Cauchy–Schwarz (∫₀¹ |c(u)−a(u)| du)² ≥ 1/2 − ∫₀¹ b(u) du holds at n=3 short-grid r ∈ {2,3} but fails at r=5 by +0.01871 when b(u) is supported on residues disjoint from a(u), c(u).

## Concrete next steps

1. Prove the continuous n=3 integral inequality ∫₀¹ (4 a(u) c(u) − b(u)² − (a(u)−c(u))²) / (2(a(u)+b(u)+c(u))) du ≤ 0 for triple convolutions g = f₁*f₂*f₃ of densities on (0,1) using a marginal-adapted test function f(u) built from pairwise convolutions fᵢ*fⱼ (avoiding fixed Fourier/polynomial subspaces) or measure transport, which already settles Shamai–Verdú–Ordentlich at n=3, then adjoin endpoint atoms {0,1} to close V₁ ≤ 0 and V_{1/2} ≤ 0 for all r≥1.
2. Asymptotic fixed-r, large-n direction (Argument to develop): for n i.i.d. summands and fixed r≥2, investigate whether the gap from ln r + hₙ is ((1−1/r²)/6 + o(1))(ln n)/n via Fourier decay on Z/rZ and subgaussian mutual-information bounds.
