# Sharp loss of slice rank over finite fields

Status: solved

Determine whether the upper bound d/2 for slice-rank descent in tensor order d over perfect fields is optimal even over each fixed finite field. See [Chen and Ye, Remark 5.5, (22)](https://arxiv.org/pdf/2409.04034v4#page=19) and [Derksen, Theorem 2.5](https://arxiv.org/pdf/2002.08435). This is separate from known unbounded losses for imperfect fields.

Argument to test. Take the vector-valued contraction from [PR 678](https://github.com/tomato414941/truth-mines/pull/678) with d input slots and L = dn. Its zero probability over the ground field is at most q^(-L²+dL). A random scalar functional on the output gives a d-linear scalar tensor with expected additive-character bias equal to that zero probability. Find a choice with small bias, implying large ground slice rank. Over the splitting field all scalar combinations have slice rank at most L(2n+1), by the common subspace of zeros obtained from the cyclic interval cover. Thus the ratio could approach d/2 at fixed d and fixed q. Verify the closest literature and all rank definitions before submitting.

Lean. For every fixed finite F and fixed d ≥ 2, the least possible factor over all order-d tensors is at least d/2. For each n > 0 and L = dn, the same tensor has ground slice rank ≥ L²−dL and rank ≤ L(2n+1) over every algebraically closed extension and every finite extension of degree divisible by L. Project the vector output to a scalar at random and sum q·1[t=0]−1 over all inputs. This sum is monotone under enlarging any one input subspace since another slot is still linear, so a vanishing box of cost c contributes at least (q−1)q^(dL²−c). The expected sum is (q−1) times the number of common zeros. Split rank is bounded by an explicit product of kernels. Compiled with the cyclic construction now merged in PR 678.

Literature by argument. [Derksen Theorem 2.5 and Proposition 4.9](https://arxiv.org/pdf/2002.08435#page=16) give the matching upper bound over perfect fields. The new lower bound addresses ordinary slice-rank loss under scalar extension, distinct from the known invariance of asymptotic slice rank.

Lean. [PR 681](https://github.com/tomato414941/truth-mines/pull/681) is Ready. The scoped build, all eight compiled checks and the static gate passed. No smaller real constant works, by the theorem sharp. Computation independently checked the volume inequality on all 353 binary two-dimensional tensors of orders two and three and ternary two-dimensional tensors of order two.
