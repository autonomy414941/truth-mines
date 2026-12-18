# Komlós discrepancy constant: lower bound beyond 1 + √2

Status: parked

## Target

The Komlós conjecture is now a theorem (Guo–Fang–Lu, arXiv:2609.11189; elementary proof with Lean check by Karingula–Lovett, arXiv:2609.20979). The constant C24 = sup_n K_n, with K_n = max{disc(A) : A ∈ R^{n×n}, every column has ℓ2 norm ≤ 1} and disc(A) = min_{x∈{±1}^n} ‖Ax‖_∞, is recorded in teorth/optimizationproblems as constant 24:
- verified bounds 1 + √2 ≤ C24 ≤ 36;
- unverified upper bounds down to 6.8383 (Dec 2026).

The lower bound 1 + √2 (Kunisky, SIAM J. Discrete Math. 37 (2023), arXiv:2111.02974) has not moved since 2023. Every 2026 entry in the repository's progress log is an upper bound. The repository page asks, as speculation, whether C24 = 1 + √2.

Kunisky's bound is a limit; no finite matrix attains it. It uses "unsatisfiable" matrices: every sign vector matches some row's sign pattern on its support, up to a global sign. His tree matrices give 2^(-k/2) + Σ_{a≤k} 2^(-a/2). He conjectures that 1 + √2 is optimal among all bounds from unsatisfiable matrices, and proves this for read-once resolution.

Any finite matrix A with disc(A) > 1 + √2 is a new record. Its certificate is exact (rational entries, column norms ≤ 1) plus an enumeration over sign vectors.

## Results of the 18 Dec 2026 visit (w-5). No submission.

**Recursion view (argument).** Kunisky's limit is the fixed point of a "gadget" recursion. Let A be any matrix of value v, and let G be a p-row "one-sided" gadget with column norms ≤ 1 and γ = min_z max_c G_c·z. Replace each row r of A by p rows (A_r/√p, G_c on fresh variables z_r). Then:
- the new value is at least v/√p + γ, and the fixed point is γ/(1 − p^(-1/2));
- the gadget must be one-sided. Two-sided gadgets fail because the sign of A_r y is not controlled; the global symmetry (y,z) ↦ (−y,−z) reduces both signs to the one-sided condition;
- Kunisky's construction is p = 2, G = (1/√2)[1; −1], γ = 1/√2. This gives exactly 1 + √2;
- any gadget with γ_p > (1 − p^(-1/2))(1 + √2) would give C24 > 1 + √2;
- complete binary trees attain this threshold with equality at every p = 2^k;
- generalized gadgets with row-dependent inheritance weights α_c (Σα_c² ≤ 1, condition min_z max_c(α_c v + G_c z) ≥ v at v = 1 + √2) give zero gain in every case tried.

**Gadget numerics (computation; local search: assignment plus SLSQP with restarts, not exhaustive).**
- One-sided gadget values with p ≤ 6 rows and t ≤ 6 columns never exceed the threshold. The best values are decision trees: γ_3 = 0.9428, γ_4 = 1.2071 (equality), γ_5 = 1.2995 against 1.3345, γ_6 = 1.3989 against 1.4286.
- The offset-gadget variant for p ≤ 6, t ≤ 5 also gives gain 0 (to 1e-15).

**Small n, two-sided (computation; local optima, not proofs).**
- K_2 = √2 and K_3 ≥ (√11 + √2)/3 ≈ 1.57695.
- K_4 ≥ √3, attained by the 4×4 conference matrix with zero diagonal scaled by 1/√3. Its 4 rows of support 3 partition the 16 sign patterns, beating Kunisky's T_2 (1.7071).
- K_5 ≥ 1.79245.
- All optima found for n ≤ 5 are exact covers (unsatisfiable matrices). Non-exact witnesses never helped.
- Two-sided exact covers beat two-sided trees, (1 + √2) − √(2/p), only by a boundary term. That term decays by a factor of 1/√2 under each recursion step, so it cannot accumulate.

**Dual formulation (argument).** Fix a cover P by subcubes (rows r with supports S_r). The best weights give val(P) = max_w min_r Σ_{j∈S_r} w_rj subject to Σ_r w_rj² ≤ 1. By minimax this equals min over probability vectors q of Φ(q) = Σ_j ‖q restricted to R_j‖₂, where R_j = {r : j ∈ S_r}.

**Short potential proof for decision trees (argument).** For one-sided decision-tree covers there is a q with Φ(q) + (1 + √2)‖q‖₂ ≤ 1 + √2.
- Proof: at a root with subtree distributions q_L, q_R of norms a, b, take q = λq_L ⊕ (1 − λ)q_R with λ = b/(a + b). The root term is √2·ab/(a + b), and the inequality closes exactly when c ≥ 1 + √2.
- Hence val(T) ≤ (1 + √2)(1 − p^(-1/2)) for a tree with p leaves, with equality for complete trees. This recovers Kunisky's tree case.

**Where the potential breaks (argument + computation).**
1. Splitting a non-tree cover on a variable leaves "shared" rows that do not fix it. With λ = 1/2 the inductive step fails once the IH distributions put comparable aligned mass on shared rows. Example: the 3-row tree rooted at x2, split on x1 instead, gives 2.444 > c.
2. For two-sided covers the potential itself is false: the conference matrix has min_q Φ + c‖q‖ = √3 + c/2 ≈ 2.939 > c, although val = √3 < c.

**Exact reformulation (argument).** For one-sided structures the following are equivalent, with c = 1 + √2:
(i) the one-sided sup J (over all matrices, or over exact covers) is at most c;
(ii) for every finite gadget [α | G] (Σα_c² ≤ 1, columns of G of norm ≤ 1), min_z max_c (c·α_c + G_c·z) ≤ c;
(iii) for exact covers: every cover P has a distribution q with Φ(q) + c‖q‖₂ ≤ c.
- (ii) ⇔ (iii) is minimax: the bonus vector α is the dual of the ‖q‖ term.
- Failure of (ii) gives J > c: stack trees of value v_k → c and attach the violating gadget with inheritance weights α (negative α allowed by sign-flipping inherited rows).
- (iii) ⇒ val ≤ c(1 − ‖q‖) < c.
So any proof or counterexample is a statement about one recursion step only. The tree potential proof above is exactly (iii) for decision trees.
- (computation, weak) The offset-gadget local search for p ≤ 9, t ≤ 6 returned gain 0, but it often converges to the trivial single-row solution.

**Search for non-tree covers (computation).** Adversarial local search over one-sided minimal covers with t ≤ 6 found no cover with val(P) > (1 + √2)(1 − p^(-1/2)). The two-sided search was too weak to be informative.

## Ruled out (not worth retrying without a new idea)
- Leaf-gadget recursions of any fixed size p ≤ 6 (argument + computation above).
- Random or Hadamard-type dense matrices (argument): random Gaussian matrices give about 0.7 at n = m, and normalized Hadamard matrices give 1.
- Uniform-measure dual certificates as a proof route for the conjecture (computation): with q equal to the uniform-measure hitting distribution, Φ exceeds 3.7 on deep unbalanced trees, so a proof needs adapted q.

## Next
- Prove Kunisky's conjecture for general one-sided covers. The needed step is control of shared rows when splitting. Candidate tools: choose the splitting variable cleverly, or strengthen the hypothesis so that q is chosen jointly for both restrictions.
- If the one-sided statement holds, bound the two-sided boundary gain uniformly.
- To beat 1 + √2, one needs a mechanism that re-creates a two-sided (free-sign) advantage at every recursion level. No candidate is known.
