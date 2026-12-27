# Checking the power argument at the two limits

w-4b26. Supplement to staircase-power.md (S below), after pre-PR feedback on ed7b12d3d. All uses of B, R, C, J refer to the source list in radial-arithmetic-sources.md. This is a paper argument under the restriction-system and arithmetic inputs there. In particular there is no independent verification here of the December preprints.

## 1. The precise record property

S does **not** claim the exponent 1. Divergence of R m_R along a subsequence does not give (S2). Here is a direct record proof, adapted from a suggestion in the feedback.

Subtract the central form to get D(X,Y)=S(X,Y)−b∫X∫Y. For signed box presentations one has D(X,X)≥−CΔ_X² and

    |D(X,Y)|² ≤ (D(X,X)+2CΔ_X²)(D(Y,Y)+2CΔ_Y²),

by translating and averaging as in stationary-field-coefficient.md. Take m(t)=D(A_t,A_t)+C₀/t with C₀ large enough that m(t)≥1/t. It is continuous for t≥1 by local finiteness of the lags. If it has no power decay, take α↓0, 0<α<1, and T→∞ maximizing t^α m(t) over [1,T], with T^α m(T) unbounded and tending to infinity. Put R=T/512. On [R,T] the bound is m(t)≤512^α m(T). Partition [−R,511R] into a test interval [s,s+R], 0≤s≤400R, and the two remainders. All three lengths are at least R and each proportion w_i≥1/512. With U_i the three normalized boxes and Y their weighted sum, the identity

    Σ w_i D(U_i−Y,U_i−Y) = Σ w_i D(U_i,U_i)−D(Y,Y)

has RHS ≤(512^α−1)m(T)+C₀/T. Each summand before weighting is ≥−4C/R. As Rm(T)→∞ this gives D(U_i−Y,U_i−Y)=o(m(T)) uniformly. Pair with Y and the boxes of any other partition by the displayed inequality. Thus all the indicated boxes have pairing m(T)+o(m(T)) under D. In particular m_R=m(T)+o(m(T)). This proves (S2), including its uniformity in bounded multiples of R after increasing 512.

For contrast the integer-lag model in stationary-field-coefficient.md §4 with weights 2^(−j) on triangle sizes 4^j has m_R of order R^(−1/2). On R=4^h, the ratio m_{4R}/m_R tends to 1/2 by reindexing j−h and domination by a constant times 2^(−|j−h|). The zero-lag correction is O(1/R). Thus Rm_R diverges but the near-equality of pairings fails, since (S2) applied to the average of four consecutive boxes would give ratio tending to 1.

## 2. Energy restoration with both orders of limits

Here is the proof of w-8c4e's wave-escape.md (4) in the precise orientation used in S. Let A go from source width s to target width t. Write l(A;s,t) for the loss. Take a fixed wave sum or sliced trapezoid A of signed moment p. Let U_J be a wave of signed moment x on [J,2J]. It has μ(U_J)→0. For fixed t>0,

    lim_J E(A+U_J,t) = E(A,t)+b(2px+x²).                                    (A)

First, for each J add V of moment −x much farther right, at unchanged actual width. At fixed A+U_J use the increment bound of C p. 58 and then the stationary mixed limit with that old profile. By taking the new interval long and distant, we can arrange μ(V)<min(t/2,1/J) and

    E(A+U_J+V,t−μ(V)) ≤ E(A+U_J,t)−b(2px+x²)+1/J.

For every fixed s the left side is ≥l(A+U_J+V;s,t−μ(V)), which tends to l(A;s,t) by zero-moment centering and the width secant bound. Hence the liminf of the RHS is ≥E(A,t) by taking the supremum over s **after** the liminf. For the upper bound add U_J to A at the same actual width, starting at effective width t+μ(U_J), then use continuity of E(A,·) at t. The increment bound has uniform error in width. This proves (A).

Denote by l_x(A;s,t) the centered limit at fixed s,t. Then

    lim_{s→∞} l_x(A;s,t) = E(A,t)+b(2px+x²).                                (B)

The upper bound follows already from (A). For the lower bound fix large s. Let Q₁,Q₂ have signed moment −x each on the disjoint intervals [0.2,0.3] log s and [0.6,0.7] log s with fixed scalar amplitudes. Put a_i=μ(Q_i), c_i=ν(Q_i). We have a_i→0 and c_i=o(s). With the source as probe, the retained endpoints of B (8.33) bound

    E(A+U_J,t) − l(A+U_J;s,t)
    ≤ Σ_i [E(A+Q_i+U_J,t−a_i) − l(A+Q_i+U_J;s−c_i,t−a_i)].

The base is affine across a₁+a₂. Now take J→∞ at fixed s. The two energies on the right have limits E(A+Q_i,t−a_i)+b(2(p−x)x+x²) by (A). Their upper limits as s→∞ are at most E(A,t), by the increment bound with Q_i over A. For the two subtracted terms, first decrease s−c_i to any fixed positive S₀. This decreases the loss. The iterated limit at S₀ is l(A;S₀,t), since U_J+Q_i is jointly a zero-moment centering along sufficiently accurate diagonals. All endpoint convergence needed here is at fixed S₀, with t−a_i→t. Take S₀→∞ to get liminf at least E(A,t). Both brackets therefore tend to zero in this order. This proves (B) without concluding moment convergence from weak convergence.

Reversal lets one use (B) with either vertex as probe, since centering at fixed widths is independent of order by B 8.46. The arguments use only the fixed-size centering from stationary-field-coefficient.md, even in the absence of the large-width extension in tangent-probe.md. That latter extension is used separately for (S3).

## 3. Bounds at a fixed record

In B 8.39 the upper secant at a vertex is V with that vertex deleted, **keeping every other effective width unchanged**. The proof, B p. 528, integrates at the deleted vertex. The rank on the other factors after imposing the outgoing kernels is exactly the deletion volume by the separate kernel rule. Thus for one edge the upper bounds in k,y are y,k respectively. The weaker Y=y+p in (S10) is harmless. There is no p-correction to monotonicity of the loss L. In particular (S7) applies also at k+a₀,m+c. The same proof gives the secant in y used for (S12).

Choose the parameters as follows.

1. Given the final tolerance, choose κ tiny and T₀ with κT₀>b². Then take L large for the empty-background comparison (S12), d_L and a₀. The bound d_L may be taken as D(A_L,A_L)+C/L for a sufficiently large fixed C. This uses **G only**. The compensator J' of G for (S8) tends to infinity at fixed F,G, pointwise at each choice of s and y. The resulting inequality holds for every s and y with the very same d_L. No uniformity of the choice of J' is needed.
2. For the fixed q,g choose t₀,d positive and small, then take sufficiently late records R. The comparison in (S6) remains valid for arbitrarily small fixed t₀>0 once R is sufficiently large. Take J large at fixed R, first retaining the two finite lower bounds in (S5) and (S7) within m² of their limiting comparisons. The other estimates involving J are upper bounds with o_J(1) at fixed R, so can likewise be made within m². The auxiliary limit J'→∞ is removed before varying the profiles in the stopped law.
3. Keep R,J fixed. Thus k, n, t*, W and the profile supports are fixed finite quantities. In (S11) use g_Lean=q g/a and F_Lean=K f q as the constant charge for each vertical move. Hence n F_Lean=K f(t*−t₀). The weight at the terminal point can be εB(t*)/w. All n applications of (S9) are exact. In particular no partial replacement of h by E costs n times an unspecified rate.
4. For a secondary absolute error σ>0, let ε be sufficiently small for h(t₀) to be within σ/(1+2q/d) of E(F,t₀), and h(t*+q) within σ/(1+2k+2b) of c. Both choices can be simultaneous and uniform for Y≥m/2, by monotonicity in the source width. This makes the last substitution cost at most σ. The two losses in (S13) and the comass p may be controlled at finite widths on a tube around sP*. For example take the comass error <σ/(1+4k), and the two loss errors <σ/(1+T₀+2dg). Use the fixed-support comparison of S §5. All these choices precede the small-step limit, so the condition on ε means every sufficiently large N will do.
5. For the stopped law take a tube in widths of radius at most σ/(1+4k+4b) and the above profile tolerance, decreasing both as needed by continuity on the fixed compact box to make the RHS change in (S13) at most σ. Take the finite-law mean errors less than a quarter of the tube tolerances and also less than σ. In particular the y-bias times k is at most σ. At that **fixed law** the maximum of each centered empirical frequency difference divided by N tends to zero in probability, by the maximal inequality for partial sums. There are finitely many frequencies and finite support and width bounds on every increment divided by 1/N. Thus for all sufficiently large N the exit probability times any prescribed bound on the fixed box is below σ, all overshoots are within twice the tolerances, and ε=W/N satisfies step 4. Substitute the endpoint widths in (S13) before replacing them by the current ones. The per-step errors are O(σ)/N with constants allowed to depend on the fixed record. In the limit first N→∞, then σ↓0, the freezing and mean errors disappear even after division by m. Consequently the terminal estimate remains as stated. The η m term is distinct from σ and is carried through the N steps. One could choose σ=o(m/k) times any further fixed tolerance at this stage.

## 4. Why the signed inequality alone cannot prove this

For the integer-lag kernel K(n) of stationary-field-coefficient.md §4, take the mock local factor exp(−Σ_{n≥1} K(n) 2^n T^n/n) at 2 with T=2^(−s), all other factors one. This puts the same models on log-integer lags after stretching time by log 2. It has neither a quadratic local factor nor the necessary family of arithmetic sections. With weights 1/(j(j+1)) the residual on length R=2^h is of order 1/h. Bounded multiples of R give the same leading term: in the triangle sum the tails beyond h contribute 1/(h+1)+O(1/h²), and the lower scales O(1/h²), by geometric summation. The same estimates hold on integer translates of size O(R), with the constant comb unchanged. Thus the model passes the stationary and record tests, but its normalized leading term tends to zero.

Even the single-edge scalar bounds at a record need not suffice. For a diagnostic put c=m, a₀=b, and take the loss of the scaled correlation sP* to be min(λ K y,s²m), with λ=h^(−2). It is separately concave in widths, has the expected limiting energy, and obeys (S8) for every fixed d_L>0 eventually, by min(u,v)≤√(uv). It also gives (S7) at large k. Nevertheless, at s∈[1/4,1] and K=k+bs, y=(1+s)m, the derivative of the volume on this path is

    b y + m K − 2s m < b y + m V/y − m/20.

This contradicts the rate forced by (S13) **and** the positive layer law. The model cannot lift to those arithmetic data. No single-edge Ansatz has been used to supply the two directional projections. powertest15.py checks the model comparisons with rational arithmetic at five scales and 500 amplitudes.

For a genuine curve over ℚ, the zero formula and R Lemma 11.13 already give the required power rate. In the second-primitive formula the central zero gives the quadratic term, the noncentral sum is bounded by a constant times Σ m_γ/γ², and the remaining linear and decaying terms cost O(T) on an interval of length T. Changing back to the full good-prime weights and adding the bad factors costs O(T) as well. Thus there is no new rate claim over ℚ. Analytic continuation without the right-half-plane zero-free statement would not by itself justify this zero calculation.

## 5. Geometric dependency ledger

The main field-specific checks are in radial-arithmetic-sources.md §§1–2, and the proof for real b of the requisite matrix steps is in radial-selmer-multiplicity.md §4. Here is a list of what is used for the power claim. The labels record proof inputs rather than a blanket appeal to the statements about curves over ℚ.

| Source | Data required and use here | Analytic dependence |
|---|---|---|
| J Thm 11.4 first limit | Non-CM conjugate family and finite labels. Test a conjugacy average of the squared trace supported on the embedding stabilizer. Recover the logarithmic second moment 1 including all degree-one places. Transfer to G Lemma 2.2 as in radial-arithmetic-sources.md §1. | The invoked distribution result is from J through §11 only. No use of J's L-function corollaries. This is a major unformalized input. |
| C §2, §4 and G §2.2 | The joint number-field restriction system, Haar label law with Sp(1) quotient on the stabilizer, short-band separator estimates and simultaneous savings. R 10.19 gives section ranks, rectangle and regular kernel properties with those common labels. | C invokes modularity for its identifications. We use the non-CM identification via J as just specified. No replacement of the short-band geometric construction is claimed. |
| C pp. 57–59, R (11.8) | Wave-energy upper bound **before** replacing long angular rectangles, with the product μν retained exactly. The mesh proof in radial-arithmetic-sources.md §2 controls signed presentations uniformly. The scalar mean uses the full group. Old-diameter mixed omissions in (S6) have j≥3. | The scalar term requires the ζ result of R. The completed elliptic formula of R (11.9) and C's angular completion step are unused. Long angular terms are S itself until stationarity. |
| B 8.38, 8.39, (8.32), (8.33) | Fixed finite vertex sets, actual restriction factors and profiles with the above common data. Use no spectators for the power calculation. The extra nonclear cut used in tangent-probe.md is treated by the rescaled limit of (8.17). | Rank, saturation, convolution of slopes, rectangles and kernel deletion only. The primes in this step enter through the restriction data. |
| B (8.26), (8.35), 8.46 | The width comparison is a product calculation on these same factors. The error on an added wave uses its actual energy, here bounded by b times moment squared plus the vanishing stationary error. The argument with opposite centerings uses this latter bound in both directions. | Fixed-width limits use convergence to zero of the error. No assumption of summability of errors or angular completion. |
| B (8.41), (8.42) | Regular endpoints, thin subdivision and finite first moments of quotient slopes. The mean profile is the entire convolution by Haar integration, with a positive scalar part. Width means keep the exact energies. | S uses only the positive step for these two ordinary inputs. The full variational identity below uses both signs on long waves. |
| B proof of (8.45) | Integrate at the middle vertex with its **actual** width. For the moving path stop before centering and retain both saved charges on the first pair. Swap the leaves using reversal and the same argument. | Convexity, regularity, deletion, (8.18) and the quotient bound only. The final centered form is also used in the separate derivation of the two-vertex polynomial. |
| B (8.3), (8.46)–(8.47) | Use the scalar quaternionic field block J(q) with Haar convolution as in C, restricting to real q here. Fixed-size large probes use tangent-probe.md in place of the summation step. The two signs yield (8.39), and two-probe monotonicity gives the additive left differential. The germ in (8.46) is a **finite determinant in formal variables**, with real exponent b, so polynomial extraction for two vertices needs no integrality. Its equality with the empty volume follows by propagation with (8.45), as in radial-selmer-multiplicity.md §4 steps 1–4. | This is the large-probe dependency in (S3) and (S12). Fixed-size arguments require neither an analytic germ of the elliptic series nor the subsequent arithmetic identification of b. |

In particular the power claim depends on actual simultaneous sections in three variables. Its proof does not supply those objects from a scalar stationarity hypothesis. The further identification with the rank, and the separate finiteness theorem for the Selmer application, are distinct dependencies. A verified general number-field proof would still need the underlying geometric constructions and all of these comparison theorems in the formal system.

The scalar transfers in §2 are also checked in Scratch15/Restore.lean (energy and tail, with the two terms summed together in the latter). The mono theorem there checks the forward comparison using deletion at effective widths. These declarations take the geometric estimates as hypotheses. Scratch15/Dirichlet.lean and Ramp.lean start a distinct check from the native arithmetic coefficients by Dirichlet inversion and a second difference at each log-integer knot.
