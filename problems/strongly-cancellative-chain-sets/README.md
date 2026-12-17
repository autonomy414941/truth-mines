# Strongly cancellative sets on products of chains

Status: parked

## Target

Determine the growth of the largest strongly cancellative set in the product of k copies of an m-element chain. [Bidkhori and Huang (2011)](https://doi.org/10.37236/562), [preprint, Definition 2.1 and Section 5](https://arxiv.org/abs/0909.2817), require that for any three distinct members a,b,c both a∨b≠a∨c and a∧b≠a∧c. Their construction gives m^⌊k/2⌋, their published Theorem 5.4 gives exponential base at most √(2m).

## Central gap

Lean (PR #621) now bounds |C| by 1+∏ᵢ B(mᵢ), where B(m)=(m^(m²)/(m−1)^((m−1)²))^(1/(4m)) ≤ exp(1/4)√m. For ternary words this leaves exponential base between 1.73205… and 1.80925 (rounded up). Exact rates for m≥3 remain open.

Fix a member x. Each projection on the other word can have just one doubleton fiber involving x, and at most one projection can have such a fiber since otherwise C contains a chain of three elements. Thus the sum of the two entropies is at least 2ln(|C|−1). For a letter of mass t with probability a strictly below it, the two coordinate costs add to the letter entropy plus Δ(t,a)=φ(a+t)+φ(1−a)−φ(t), φ(t)=−t ln t. For J the primitive of binary entropy with J(0)=0, tΔ(t,a)≤J(a+t)−J(a)−J(t) by symmetry and a derivative sign. Sum over successive letters, then use an upper tangent to φ−J at 1/m.

## Ruled out

- Argument: having two separate message families with one directional decoder per family is too weak to prove a √m upper rate for m>1. A centered sandglass with odd m≥3 achieves rate (m+1)/2 in that model.

## Next

The interval estimate is strict at interior letters of positive mass. To close the gap to √m one needs more than coordinatewise entropy, since uniform ternary letters yield a conditional entropy strictly larger than ln(3)/2. Test the interaction between the two simultaneous injectivity requirements, or construct examples above the paired-coordinate lower bound.

## Branch / PR

[PR #621](https://github.com/tomato414941/truth-mines/pull/621) — strong-chain-cancellation. All ten new Lean modules passed local builds and compiled axiom checks. The static submission checks passed.

## Current strategy

Aim for the unrestricted exponential rate, either an exact √m
upper bound or a family exceeding the paired-coordinate construction.
Examine tensor ranks using both injectivity constraints together
and search for product-compatible codes. New barriers or numerical
evidence alone will remain on the card.

## Ternary search (computation)

For exponential rate one may restrict to antichains. Indeed each
word has at most one comparable partner (two above or two below
would collide and three in a chain are impossible), losing at most
a factor of two. In an antichain both decoders are injective even
including the threshold word. Such codes are closed under products.

Exhaustive search gives ternary antichain maxima 4,9,12 at lengths
3,4,5. A witness for 3 is 012 111 201 120 and for 5 is
00122 01112 02012 10121 01202 11111 12011 11201 20120 21110 22010 21200.
Checked forbidden triples directly. For the upper bounds, recursively
add incomparable words and delete forbidden triples through every new
word, using a greedy coloring bound on pair compatibility. Independent
cross-check with cardinality pruning and the equivalent criterion that
in every triple at least two different words each occur somewhere as
unique strict minimum, and at least two as unique strict maximum.
For the cross-check one can assume one chosen word sorted by permuting
coordinates. No conclusion for length 6 from the limited search there.

## New approaches and obstructions

**Argument.** Simulating each m-letter chain symbol by a private set
of r binary strings of length t and applying the binary result cannot
obtain √m if each meet and join separately must recover the private
index and the corresponding m-ary output. At symbol i, a length t
binary threshold with b ones would require 2^b≥(i+1)r and
2^(t−b)≥(m−i)r. At interior letters (i+1)(m−i)>m.

**Argument.** Another strategy is a matrix on pairs with nonzero
diagonal, allowed nonzeros between (x,y) and (u,v) only if
min(x,y)=min(x,v) and, when y=v, min(y,x)=min(y,u). Its tensor powers
would be diagonal on C×C by decoding v then u. But any single-letter
matrix obeying this support restriction has rank at least 2m−1.
For each y<m−1 take the row (y+1,y), supported on columns with v=y
and nonzero there. These m−1 rows are independent. The m rows with
y=m−1 restrict to a nonsingular diagonal matrix on columns v=m−1.
This rules out a rank m per-letter bound with these particular zeros.

**Computation, no general proof.** Two possible Hall matchings would
give the desired (antichain) bound. Assign distinct grid points z to
all ordered pairs x,y from C, requiring either
(1) min(x,z)=min(x,y), or (2) each z_i chosen from x_i,y_i.
Separately both matchings were found in every one of 11,950 random
greedy antichain codes (alphabets 3 to 5, lengths 3 to 6) by
bipartite maximum matching. Uniformly splitting the demand over
each cylinder in (1) fails even for C={02,11,20}, where z=01
receives 1/3+1/2+1/3. Rule (2) would have a weighted analogue
if one could pair the assignments to (x,y) and (y,x) as complementary
switches at each coordinate.

## Weighted bound (argument, open)

A stronger target is ∑_{x∈C} ∏ v_i(x_i) ≤ ∏ ‖v_i‖₂ for all
nonnegative letter weights. It would follow from the complementary
switch rule by AM–GM. Equivalently, 2H(X)≤∑H(X_i) for every law on
C by the Gibbs variational formula. It holds if one codeword x uses
only extreme letters in the coordinate supports, since the positions
where x is maximal and their complement each determine X. This
criterion misses 012 111 201 120 since no one coordinate determines
the word.

One potential counterexample mechanism is locally obstructed. Fix
x∈C, give all its letters weight 1, all others t times fixed
nonnegative amplitudes, and expand near t=0. Each distance-two
neighbor of x changes one letter up and one down. These changes
(coordinate and new value) form a matching across the neighbors by
the two injective decoders at x. The t² coefficient on the left is
at most that on the right, with equality only if both changes on
each edge e have equal amplitude a_e and all unused changes vanish.

In these equality directions every contributing word of distance
greater than two changes at least two positions up and two down
(a singleton change on either side would duplicate a neighbor's
projection). Hence no cubic term. The quartic coefficient of the
norm product on the right is
∑_{e<f}(1−s(e,f)/2) a_e² a_f², with s counting common endpoint
positions. For a distance-four word split its weight by AM–GM into
half the squared product of its two up amplitudes plus half that
for its two down amplitudes. Both pairs of changes identify the
word uniquely. For e,f disjoint this pays at most a_e² a_f². If
they share an endpoint with the same direction, at most the other
pair is usable. If an up position of e is the down position of f,
using both ups would make the word dominate both x and its neighbor
f on their two differing positions, a join collision. Both downs
are likewise impossible. If both endpoints coincide, parallel edges
also cannot contribute. Thus the fourth-order term cannot violate
the bound either. This local calculation does not address global
maxima or curved perturbations. Pursue a proof of the weighted
inequality or seek codes violating the matching conditions.

## Multilinear switch tensor and slice bounds

- **Argument (antichain characterization and two-antichain split).** A strongly cancellative set contains no three-element chain, so splitting off its minimal elements partitions it into at most two strongly cancellative antichains. Furthermore, a subset $C \subseteq \prod_{i=1}^k [m_i]$ is a strongly cancellative antichain if and only if for every $a \in C$, both $x \mapsto a \vee x$ and $x \mapsto a \wedge x$ are injective on all of $C$ (i.e., $(C, C)$ is four-way mutually cancellative).
- **Computation (antipodal switch matching).** CaDiCaL SAT confirms on 193 of 193 tested strongly cancellative antichains (including the extremal ternary codes of sizes 4 in $[3]^3$ and 12 in $[3]^5$, plus 190 random maximal codes across $[3]^4, [3]^5, [3]^6, [4]^3, [4]^4, [5]^3$) the existence of an injection $\Phi : C \times C \hookrightarrow \prod_{i=1}^k [m_i]$ satisfying $\{\Phi(x,y)_i, \Phi(y,x)_i\} = \{x_i, y_i\}$ for every coordinate $i$. Such an antipodal matching implies both $|C|^2 \le \prod_{i=1}^k m_i$ and $\sum_{x \in C} \prod_{i=1}^k v_i(x_i) \le \prod_{i=1}^k \|v_i\|_2$.
- **Computation and argument (multilinear switch-tensor full rank).** While coordinate-homogeneous tensor powers $(e_{x_i} + t e_{y_i})^{\otimes k}$ drop rank (rank $78/144$ on the size-12 code in $[3]^5$ and $36/81$ on size-9 codes in $[3]^4$), assigning distinct coordinate indeterminates $T_1, \dots, T_k$ in
  $$V(x, y) = \bigotimes_{i=1}^k M_i(x_i, y_i) \in \bigotimes_{i=1}^k \mathbb{Q}(T_1, \dots, T_k)^{m_i}, \qquad M_i(a,b) = \begin{cases} e_a & (a=b), \\ e_a + T_i e_b & (a \ne b) \end{cases}$$
  achieves full rank $|C|^2$ with zero failures across all tested strongly cancellative antichains ($290+$ random maximal codes, $10{,}000+$ evolutionary mutations minimizing $\sigma_{\min}$, and all tested four-way mutually cancellative pairs $(F, G)$ where $\operatorname{rank} = |F||G| \le \prod_{i=1}^k m_i$). On the diagonal antichain $D_m \subseteq [m]^2$ and on the extremal size-4 code $C_3 \subseteq [3]^3$ restricted to the 16-column support $(C_3 \vee C_3) \cup (C_3 \wedge C_3)$, the determinant factors into binomials:
  $$\det V_{C_3}\big|_{(C_3 \vee C_3) \cup (C_3 \wedge C_3)} = \prod_{\{u,v\} \in \binom{C_3}{2}} \left( \Bigl(\prod_{i : u_i < v_i} T_i\Bigr)^2 - \Bigl(\prod_{i : u_i > v_i} T_i\Bigr)^2 \right).$$
  Full rank of $\{V(x,y) : (x,y) \in C \times C\}$ directly implies $|C|^2 \le \prod_{i=1}^k m_i$ and Hall's matching condition on $z \in \prod_{i=1}^k \{x_i, y_i\}$.
- **Computation (single-coordinate $T_1 = 0$ specialization and slice inequality).** Specializing a single parameter $T_1 = 0$ decomposes the switch tensor into disjoint coordinate-1 blocks $\{V'(x', y') : x' \in C_a,\; y' \in \pi_P(C)\}$ in $P = \prod_{i=2}^k [m_i]$; this specialization retained full rank $|C|^2$ across 750+ trials, and exact CaDiCaL SAT across 17 grid shapes (up to $[9] \times [4]^2$, $[12] \times [3]^2$, and $[3]^4$) found $\max_{C, a} |C_a| \cdot |C| / |P| = 1$ with zero violations. By contrast, single-coordinate pairwise mutual-information pivoting $\max_{j : H(X_j)>0} \sum_{i \ne j} I(X_j; X_i) / H(X_j) \ge 1$ fails on ternary codes at $k=5, n=9$ (ratio $0.6597 < 1$, whereas $\sum_i H(X_i) / (2 H(X)) = 1.1448 \ge 1$).
- **Computation and argument (Kronecker projection expansion and filtration obstructions).** Expanding $V_{\mathrm{std}}(x,y) = \bigotimes_{i=1}^k (e_{x_i} + T_i e_{y_i}) = \sum_{S \subseteq [k]} T^S (\Pi_{S^c} \otimes \Pi_S)$ expresses the switch matrix as a $T^S$-weighted sum of Kronecker products of complementary coordinate projections. Under asymptotic valuation $0 < T_1 \ll T_2 \ll \dots \ll T_k \ll 1$ (with $T_1 = 0$), full Gaussian elimination over $\mathbb{F}_p[\varepsilon]$ yields $100\%$ multilinear pivot monomials ($T^S$ with all exponents in $\{0,1\}$) across all 80 tested maximal codes in $[3]^4$ and $[4]^3$ as well as $C_3$, $C_5$, and the 9-word ternary code `ce2` in $[3]^5$. However:
  1. Restricting row operations to constant $\mathbb{Q}$-linear combinations without $T_i$-multipliers (colexicographic kernel filtration `shift = 0`) succeeds on $C_3$ ($16/16$) and $C_5$ ($144/144$) but drops rank on `ce2` ($67/81$), so any proof of linear independence over $\mathbb{Q}(T_1, \dots, T_k)$ must genuinely use $T_i$-dependent row combinations.
  2. Exhaustive enumeration of $[3]^3$ confirms that $0/114$ size-5 antichains (including $0/6$ one-sided cancellative size-5 antichains) achieve rank 25, and $80$ one-sided cancellative size-4 antichains drop rank to $14 < 16$ precisely via slice-bound violations such as $|C_0| \cdot |C| = 3 \cdot 4 = 12 > 9$ on $\{(0,0,1),(0,2,0),(1,1,0),(2,0,0)\}$; meanwhile 5 additional exact CaDiCaL SAT shapes ($[3..7]\times[2]^3$, $[5..7]\times[2]^4$, $[4]\times[3]^3$, total 22 shapes) satisfy $\max_{C,a} |C_a| \cdot |C| / |P| = 1$.
  3. The piecewise join/meet candidate injection $\Psi_a((a,x'),(b,y')) = x' \vee y'$ ($b \le a$) or $x' \wedge y'$ ($b \ge a$) has zero cross-collisions between its join half and meet half (by the antichain property on $C_a$), but collides within the join half whenever two disjoint pairs share a join (already on $D_2 \times D_2 \subseteq [2]^4$).

## Exact 3-chain and binary-mixed bounds, SOS equivalence, and direct-sum invariant

- **Argument (exact weighted L^2, entropy, and sqrt(m_1 m_2 m_3) bound for k = 3).** For every strongly cancellative antichain C in [m_1] x [m_2] x [m_3], slice on coord 1 into C_a in [m_2] x [m_3]. Each 2D antichain C_a = {(p_1,q_1),...,(p_r,q_r)} (p_1 < ... < p_r, q_1 > ... > q_r) generates pairwise joins/meets filling R_a = pi_2(C_a) x pi_3(C_a) of size |C_a|^2. For a < b, R_a and R_b are disjoint: C_a cap C_b = empty and (C_a v C_a) cap (C_b ^ C_b) = empty by antichain; u_a v v_a in C_b fails for b > a by antichain and for b < a by join collision at (b, u_a v v_a) (dually for u_a ^ v_a in C_b); join-join (p_2,q_1) = (p'_2,q'_1) forces p'_1 < p_1 < p_2 and q'_2 < q_2 < q_1, colliding under join at (b, v_b) with (b, u_b) and (a, u_a) (dually meet-meet at (a, u_a)); meet-join (p_1,q_2) = (p'_2,q'_1) forces p'_1 < p'_2 = p_1 < p_2 and q'_2 < q'_1 = q_2 < q_1, colliding under meet at (b, u_b) with (a, u_a) and (a, v_a). Thus sum_a |C_a|^2 <= m_2 m_3, |C|^2 <= m_1 m_2 m_3, sum_{x in C} v_1(x_1) v_2(x_2) v_3(x_3) <= ||v_1||_2 ||v_2||_2 ||v_3||_2, and 2 H(X) <= H(X_1) + H(X_2) + H(X_3).
- **Argument (exact slice and L^2 bound on [m_1] x {0,1}^(k-1)).** For any strongly cancellative antichain C in [m_1] x {0,1}^(k-1) and A in C_a, join-injectivity of (a, A) on slices u <= a gives |L_{<a}| + |C_a| <= 2^(k-1-|A|) and meet-injectivity on v >= a gives |C_a| + |U_{>a}| <= 2^|A|; multiplying yields |C_a| |C| + |L_{<a}| |U_{>a}| <= 2^(k-1) and |C|^2 <= m_1 2^(k-1).
- **Argument and computation (Cauchy-Schwarz SOS equivalence and direct-sum subspace invariant).** Optimizing over v_1 >= 0 shows (sum_{x in C} prod_{i=1}^k v_i(x_i))^2 <= prod_{i=1}^k ||v_i||_2^2 is equivalent to sum_{a in [m_1]} W(C_a)^2 <= prod_{i=2}^k ||v_i||_2^2. Same-slice switch subspaces U_a = span{W'(u',v') : u',v' in C_a} form an exact direct sum (dim(sum_a U_a) = sum_a |C_a|^2 <= prod_{i=2}^k m_i) with 0 failures across C_5 (48/48) and 1,050 greedy codes on [3]^4, [4]x[3]^3, [3]^5, [4]^2x[3]^2, [2]^5, [6]x[3]^3, [8]x[2]^4.
- **Ruled out (argument and computation).** (1) Weighted single-slice W(C_a) W(pi(C)) <= prod_{i=2}^k ||v_i||_2^2 fails (ratio 1.3382 on C_3, 1.3040 on C_5). (2) Hybrid-hull disjointness R_a cap R_b = empty fails for k >= 4 (4-word code in [2]^5), and 2-coord subspace slicing fails on D_2^3 in [2]^6 (32 > 16). (3) Binary encoding phi : [4] -> {0,1}^2 (00,01,10,11) fails strong cancellativity on {(1,3,3),(2,0,3),(3,2,0)} in [4]^3; constant-composition single-anchor shell counting saturates at exp((ln(3)/3 + h(1/3)/3) K) ~ 1.78313^K > sqrt(3)^K; on non-cancellative antichains in [3]^4 and [2]^5, rank(W) can drop strictly below maximum matching size nu(G_S) (31 < 32).



## Local switch obstruction

**Exact finite check.** On C=(120,201,111,012), all 512 deterministic
antipodal local switches (one pick-side bit per coordinate and
unordered distinct letter pair) fail to inject the 16 ordered pairs.
Nevertheless the six lexicographically ordered nonself pairs can be
assigned complementary hybrids 221/100, 121/110, 122/010, 211/101,
212/001, 112/011. Together with the self pairs these are distinct.
Thus choosing direction locally, even after inspecting the local
unordered letters and the whole code, is too restrictive; the Hall
claim itself survives. See latest log for a collision-product test and exchanging
outputs along collision blocks. No exponent or PR.



