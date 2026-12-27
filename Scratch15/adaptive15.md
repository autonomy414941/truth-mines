# Spreading without a quantitative probe estimate

w-4b26. Write B for OpenAI, *On the Birch and Swinnerton-Dyer conjecture for elliptic curves over Q* (19 Dec 2026). This note addresses the remaining varying-dimension issue of tangent-probe.md. It works with the quaternionic field coefficient of Chandler, §7.2, d=4. The arithmetic hypotheses and the fixed-size proof are separate issues. Here is an abstract implication, **not** an arbitrary-isometry version of B (8.6).

## Statement and hypotheses

Take an integer b≥1. Suppose for each finite size we have the continuous centered volumes with nonnegative order monotonicity, product, untouched-row scaling, zero and product bounds, and the variation rule of B 8.21(ii) through (8.3), and the repeated pivot of B 8.49. No speed of convergence in (8.3) is assumed. Take the common-profile backgrounds of B 9.8 only, fixed on the individual indices, with any fixed list of wave windows and compact sets of admissible wave coefficients. We use joint continuity for each fixed size. Windows can run through any countable list, so in particular all fixed integer b₀ in B 9.17–18 are allowed.

For this continuity, two nearly equal waves with the same window can be increased to a common wave by adding waves of amplitude O(distance of coefficients). Indeed add a large enough constant multiple of the distance to the first amplitude to cover both the amplitude and the moment differences with the factor in B (8.1). The one-sided drop in volume at fixed effective widths is small by B (8.35) applied before centering. The possible increase is bounded by the increases in the two costs times the width secant bounds, by dropping the addition at fixed actual widths. These bounds pass to the centered limit at fixed size. The constants need not be uniform in the window or the number of indices.

There are finite positive meshes H_n of mass one, mesh size tending to zero, with the following property. Replace a spread index by a column whose entries are square roots of the weights of H_n, in disjoint blocks. Allow a different n for each column, and arbitrary prefixes within each block **without renormalizing**. With U the resulting rectangular matrix and S=U*U, set

    A_U = [ D    BU*          ]
          [ UB*  I/b + U K U* ].

For fixed unexpanded sizes, as the minimum stage tends to infinity,

    V(A_U) = det(I+S K)^b V(D − B(I+S K)^{-1} S B*) + o(1).          (A)

This holds locally uniformly for I+K>0 and bounded individual data as above, for every prefix choice. For whole blocks this is precisely the determinant and Schur formula needed in B §9.2. No tags are touched by any background. The determinant on a product means its real representation determinant to the power 1/4. On the positive domain it agrees with the Moore determinant of I+S^{1/2} K S^{1/2}. Near S we use its smooth positive extension.

## 1. Stability on each summable history

Put M(A)=exp(Σ_i (b A_ii − 1)). The product bound gives V≤M. If M(A) is bounded, volume changes by O(δ) for any Hermitian change of trace norm ≤δ≤1. Indeed sandwich by adding and subtracting the absolute value. The positive unit-trace ray has slopes controlled at the point by its value one step further by monotonicity and convexity, bounded by M(A)exp(b). This also bounds R_t(A,p) uniformly for bounded columns by (8.3). All estimates here allow arbitrary numbers of tags. Each pure diagonal 1/b contributes zero to the exponent, and the other summands in A_U have bounded trace norm for bounded unexpanded data and U of bounded norm.

Fix a finite number of ordered lists of weights with sums at most one, finite or countably infinite. Allow U to consist of arbitrary **finite prefixes** of those lists, including repetitions on separate supports. Write p_U=(p,Uq), varying D,B,K,p,q on any fixed compact set (no positivity needed). We can also append at most one extra entry of arbitrary size in [0,1] at the end of each list. For every a>0, ε>0,

    R_t(A_U,p_U) ≥ (V(A_U) − V(A_U − a[p_U]))/a − ε,                (1)

for all sufficiently large t, **uniform over this family**. The threshold may depend on the entire infinite lists. Here [z]=zz*. We show this with a probe of fixed support at a repeated pivot.

Append b untouched indices, write e for their all-one column, r=(0,−e) and

    X = diag(A_U,0) + [(p_U,e)].

Then by B 8.49 as used on B p. 555,

    V(X)= b! V(A_U),   R_{t+b}(X,r) = b! (b V(A_U) + R_t(A_U,p_U)).

We claim that for each fixed 0<d<1 and ζ>0, uniformly in this family,

    R_{t+b}(X,r) ≥ (V(X) − V(X−d[r]))/d − ζ.                       (2)

In bounded dimension, use the pointwise supremum (8.3) and the backward secant lower bound for that supremum. The open sets where the desired strict inequality holds cover the compact data and increase with t. Here both the loss at fixed t and the fixed secant are continuous.

For the unbounded case, truncate the lists far enough that the sum of all tail weights in a test is at most δ², including multiplicities, with 0<δ<1. Retain any optional last entries in the head. Reorder by putting the repeated pivot in the head and write U=(U₀;W). The split comparison has head X₀ and tail I/b. Put

    P₀=diag(I_ind, U₀ U₀*, I_b),       P₁=W W*/δ².

There is a uniform C such that

    X ≥ (X₀ − CδP₀) ⊕ (I/b − CδP₁) = Y ⊕ Z.

Indeed the off-diagonal rectangle has form diag(I,U₀,I_b) L W* with L bounded, and the tail perturbation has form W L' W* with L' bounded. Apply 2uv≤δu²+v²/δ. The difference from the lower comparison has trace norm O(δ) by taking traces. Both P's have bounded trace, independently of the truncation. In particular V(Z)=1+O(δ) by the product and Lipschitz bounds.

By monotonicity and the product rule, R_{t+b}(X,r)≥R_{t+b}(Y,r)V(Z). Apply the bounded-dimension assertion to Y with error ζ/4, taking the compact family of head data for this truncation. After multiplication we have the secant at Y⊕Z, with error at most ζ/2. Replacing that secant by the one at X costs O(δ/d). Choose δ first, then take t sufficiently large. This proves (2). No term tδ occurs.

By repeated pivot V(X−d[r])=b!(1−d)^b V(A_U − d[p_U]/(1−d)). The secant in (2) divided by b! therefore equals

    b V(A_U) + (V(A_U)−V(A_U − d[p_U]/(1−d)))/(d/(1−d)) + O(d).

This uses the uniform secant bound above. Choose d sufficiently small with d/(1−d)≤a, then ζ small. Convexity proves (1).

## 2. Choosing a common finite mesh

At stage n consider at most n columns and n individual indices, all unexpanded coefficients and probe data bounded by n, and at most n background waves per edge in the first n windows with coefficients bounded by n. Use a_n=1/n and ε_n=1/n in (1). At any finite prefix P of the new mesh, test all column choices from any prefix of any **earlier** mesh or any prefix of P, allowing one optional last entry per column. Find the least integer k≥0 so that for all h≤1/(k+1), h>0,

* h≤1/n,
* t=1/h+λ≥1 for |λ|≤n,
* (1) holds for this t, on all tested data.

The finite-size result guarantees a k. Add the weight min(1−mass(P),1/(k+1)), stopping at one. If the procedure were infinite, its own list would have sum at most one. Applying §1 to that list and the earlier finite lists gives one k working for every step. Thus the chosen thresholds 1/(k+1) are bounded away from zero, a contradiction. This is the finite termination implication checked in Scratch15/Mesh.lean.

In deleting entries from several blocks, always remove in reverse order of (stage, position) with ties broken arbitrarily. All remaining columns are covered by the test for that step. The optional last entries handle ties between blocks using the same stage. In particular a possibly much larger number of tags in one of the other blocks causes no uniformity problem.

## 3. Interleaving the Schur steps

For z in a fixed small neighborhood of the cube [0,1]^k put Z=diag(z), G(z)=det(I+ZK) and T(z)=(I+ZK)^{-1}Z. For I+K in a compact positive definite set these are smooth and bounded, with G bounded away from zero. On the cube this follows by factoring through Z^{1/2}, and compactness gives the neighborhood. Use the deformed data

    [ D_z    B_z ] = [ D  B ] − [ B ] T(z) [ B* K ].
    [ B_z*   K_z ]   [ B* K ]   [ K ]

Let A_U(z) use this data and F_U(z)=G(z)^b V(A_U(z)). They have uniformly bounded variation in the following precise sense. Changing z by h in coordinate i gives, with κ=(K_z)_ii, p=((B_z)e_i,U(K_z)e_i),

    G(z+h e_i) = G(z)(1+hκ),
    A_U(z+h e_i) = A_U(z) − h[p]/(1+hκ).

These follow by rank-one inversion, using that κ is real. In particular F_U is uniformly bounded and Lipschitz on a slightly smaller box by §1. For the leaf of mass h in column i let U' be U with this leaf restored. Row scaling gives exactly

    V(A_U'(z)) = (1+bκh)V(A_U(z)) − h R_t(A_U(z),p),    t=1/h+bκ.

For every sufficiently late stage n of this leaf, §2 applies with λ=bκ, since all deformed data lie within a fixed compact set. Denote by L_z the left derivative at A_U(z) along [p]. The loss is between the backward secant of step a_n less ε_n and L_z. The backward secant of step h/(1+hκ) is between the backward secant of step 2a_n and L_z. The discrepancy of the two quantities is bounded by

    ε_n + L_z − (V(A_U(z)) − V(A_U(z)−2a_n[p]))/(2a_n).

This bound has integral O(ε_n+a_n) on the smaller box with constants independent of the number of leaves. To see this hold the other coordinates fixed and start the line at z_i=0. Write p₀ and κ₀ for the corresponding data, g=1+z_i κ₀. Then p=p₀/g, A_U(z)=A_U(z_i=0)+v[p₀], v=−z_i/g and dv/dz_i=−1/g². For the convex volume along this line write f for its bounded nondecreasing left derivative. The difference after ε_n is at most

    g^{-2} (f(v) − f(v−C a_n)).

The parameter stays in a bounded interval because g is a ratio of G's. The integral in v is bounded by the two end intervals times the uniform slope bound. This proves the estimate also on any translate of a fixed small box about zero inside the smaller box. Expanding (1+hκ)^b and using the uniform secant bound now gives

    ∥F_U'(z) − F_U(z+h e_i)∥_{L¹(dz)} ≤ C h (ε_n + a_n + h).

Delete in the order of §2, translating z by all previous deleted masses. Their total in each coordinate is ≤1, so the bound still applies on the fixed small box about zero. The errors sum to O(k/min n) independently of all lengths. Uniform Lipschitz continuity on the box gives convergence at zero, proving (A).

## 4. Usage in the rank argument

Replace n equal leaves by H_n, with n the stage and not the number of leaves. The ultralimit order (first waves for fixed n, then n) does not change. For the full columns approach a nonpositive-definite spread block from above as in B 9.7, giving zero by the vanishing determinant bound. Local uniformity follows from the bounded-rank trace norm estimate in §1. The derivative bounds after spreading on B p. 557 use only fixed secants and the fixed-size large-probe result. All permutations of whole blocks with the same mesh remain literal permutations.

For the critical lengths of B (9.8) use, at weight h with preceding mass s and p_s=1+s(r−1),

    ℓ=1+b h (r−1)/p_s.

The lengths are increasing in r and positive at fine mesh, and ≤1 when r≤1. For r≤c the inequality (r−1)/p_s≤c−1 gives the required available width in expanded groups. Comparing with (p_{s+h}/p_s)^b costs O(h²) uniformly on compact positive r sets. Partial products stay bounded, the whole product tends to r^b. Evaluate backwards. After shortening the last vertex and scaling its row and column by 1/√h, the coupling to the old vertices is the original column and the last diagonal becomes c−1−(r−1)/p_s. The earlier leaves are precisely an unnormalized prefix with squared norm s. Thus (A) gives B (9.9) directly, including s=0 without any normalization by s. Its final pivot vanishes. The kernel estimate is o(h) uniformly, summing to o(1) even with the preceding exit products. This proves the version of B 9.12, and likewise the fixed-background test on B pp. 605–606 before taking the background limit.

When individual groups themselves are expansions of a residual matrix, keep them at a fixed stage N while taking the auxiliary spread limit first. The resulting convergence as N grows follows by choosing a sufficiently accurate inner stage for each N and using (A) with both stages. All earlier base determinants have been divided out as in B 9.12. The assertion is uniform on compact sets of **residual** data. In detail, after fixed-size base elimination we have exactly the volume of the residual matrix with the individually expanded groups held fixed and the remaining auxiliary columns spread in the limit. This depends only on the residual matrix. The choice of inner stage can be made separately for each such test.

In B §§9.7–8 the column U_N now has entries √h. Use τ=δ h and length 1+A₀ h per individual. Link, unit head, rescaling of both penalties and the uniform product bound exp(d A₀) are unchanged. The first parameter of (9.21) is 1/(δ h), the second A₀/δ, and there are finitely many of these pairs for each approximation to V₁. Both parameters grow uniformly as δ decreases. The bounds (9.22)–(9.23) use no exchangeability of individual vertices. Each group contributes a weighted average with weights h, and Σ τ=δ per group also in the infinite-degree lower bound. The installation and cancellation in (9.25)–(9.27) use only U_N* U_N=I, and the smaller critical lengths fit since (r−1)/p_s≤r−1. All full-rank and small-kernel tests are exactly the residual tests above.

Consequently this part of the construction requires neither a rate of decay of wave errors nor uniform convergence of large probes over arbitrary backgrounds. The argument does not establish B (8.4), B 8.50, or spreading for prescribed equal meshes. It supplies the choices needed for the downstream use of those results.
