# Higher binary sum codes

Status: open

For M binary columns of length n require that different subsets of exactly h columns have different sums over the integers. Upper bound the asymptotic rate (ln M)/n. This is the adder design of [D’yachkov §1, §5.1](https://arxiv.org/pdf/1401.7505#page=45) or binary compositional channel in [D’yachkov, Polyanskii, Shchukin and Vorobyev §III.F](https://arxiv.org/pdf/1701.06085#page=5). A Bₕ code also requires uniqueness with repetitions.

## Result (Lean)

[PR 690](https://github.com/tomato414941/truth-mines/pull/690), theorem even_design_rate for every h=2s≥4. For any t≥0 put P=ln(4^s/binom(2s,s)), S=ln ∑_{−s≤i≤s} exp(t(s/2−i²)). The rate is at most PS/(s(P+S)) in nats. Theorem four_design_rate gives 0.41698915 bits for four summands, taking t=ln(1.565). The prior 1981 upper bound for B₄ was 0.4451 according to [Fan, Gu, Hachimori and Miao Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8). [Gabrys, Pattabiraman and Milenkovic Theorem 14](https://par.nsf.gov/servlets/purl/10573116#page=5) state 0.471 for subsets. All 17 Lean modules passed local builds and axiom checks.

## Proof (Lean)

The signed prefix condition has s positive and s negative slots. Write F(θ) for the phase sum over messages at roots of unity of order 2s+1 in the first a coordinates and b=n−a. The number Q of 2s-tuples with zero signed prefix sum equals E|F|^{2s}, bounded below by M^{2s} exp(−aP) by averaging over bit flips and using Jensen. For any one suffix coordinate its total squared signed sum over these tuples is at most sQ/2. Indeed replace bits by signs, expand the square, and let G be the phase sum weighted by signs. Every opposite-sign cross term before subtraction equals E|G|² |F|^{2s−2}, and every same-sign cross term is at most this. A repeated pair of positions costs at most M E|F|^{2s−2} by deleting both factors. This absorbs into εQ plus O(ε^{1−s} M^s) by a pointwise split. This step matters because (x+y)−(x+z) is independent of x, so a nonzero difference alone need not determine the pair sums.

For all-distinct tuples, coloring each slot differently makes the signed suffix sum D injective by crossing signs and applying the subset hypothesis. This bounds multiplicity by (2s)^{2s}. Summing 1+t(bs/2−||D||²) and bounding it above on injective tuples by its exponential gives an upper bound Q≤2(2s)^{2s} exp(bS)+(2(1+tbs/2)(2s)² M)^s. Balance aP=bS.

## Directions (argument)

For t=1/s, Stirling and a Gaussian sum give the upper bound (ln(πs)+1/2+o(1))/(4s) in nats, improving the binomial entropy bound (ln(πs)+1+o(1))/(4s). Breaking the leading factor-of-two gap to random coding is still open. To address odd orders, keep the even prefix moment but charge one slot by its message identity instead of contributing to the signed suffix sum. Then the remaining signed sum is over 2s−1 slots. See the separate odd-order investigation.
