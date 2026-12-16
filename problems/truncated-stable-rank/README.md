# Exact G-stable rank for truncated polynomial multiplication

Status: open

## Target
[Chang, Gesmundo and Zuiddam](https://arxiv.org/pdf/2604.19872v1#page=16) expect their Theorem 3.5 upper bound for Derksen's G-stable rank of all higher-order structure tensors of K[x]/(x^d) to be sharp. They prove equality for k=2, d=4 and leave k=3, d=3 open explicitly in Remark 3.8. The border subrank can be strictly smaller.

## Candidate approach
Argument, pending verification. In the symmetric coefficient representation take m=k+1 legs with exponents summing to D=d−1. For arbitrary bases with weights covering the support, eliminate in order of increasing weight to obtain leading monomials with the same weights. The monomial cover inequalities persist because evaluating on any tuple of pivots summing to D gives a nonzero product coefficient. Thus no basis change saves weight.
For q=floor(2D/m) and r=2D−mq, couple m−r uniform variables on [0,q] and r on [0,q+1] to have constant sum D. Average the cover inequality over permutations and that coupling. This gives exactly the desired lower bound m(q+1)(q+2)/(m(q+2)−r). Coupling should reduce to complementary pairs plus one explicit triple. Check related complete mixability and cap-set results before claiming novelty.

## Weighted generalization and strategy change
Argument. For arbitrary positive real costs α_i and m≥2 slots, expect G-stable rank at least t iff t≤(D+1)α_i for each i and 2t(∑l_i−D)≤∑α_i l_i(l_i+1) for every nonnegative integer vector l. Upper via coordinate covers and truncated slopes. Lower via uniform marginal couplings for all h_i≤D summing to 2D. Construct a loopless multigraph with degrees h. Take P=∏edges(x_i−x_j). Monomial e of P, weighted by its squared coefficient times ∏ e_i!(h_i−e_i)!, should give uniform marginals by adjoint raising and lowering operators. This replaces the special triple couplings. If C_i is the cost-free weight sum on leg i, minimize ∑ C_i/(h_i+1) over h. Compare the last gain of each used integer increment with the largest available gain. The resulting price λ lets one choose l_i=h_i or h_i+1 so that the assumed inequalities imply t∑C_i/(h_i+1)≤∑α_i C_i.
