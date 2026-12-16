# Sharp loss of slice rank over finite fields

Status: open

Determine whether the upper bound d/2 for slice-rank descent in tensor order d over perfect fields is optimal even over each fixed finite field. See [Chen and Ye, Remark 5.5, (22)](https://arxiv.org/pdf/2409.04034v4#page=19) and [Derksen, Theorem 2.5](https://arxiv.org/pdf/2002.08435). This is separate from known unbounded losses for imperfect fields.

Argument to test. Take the vector-valued contraction from [PR 678](https://github.com/tomato414941/truth-mines/pull/678) with d input slots and L = dn. Its zero probability over the ground field is at most q^(-L²+dL). A random scalar functional on the output gives a d-linear scalar tensor with expected additive-character bias equal to that zero probability. Find a choice with small bias, implying large ground slice rank. Over the splitting field all scalar combinations have slice rank at most L(2n+1), by the common subspace of zeros obtained from the cyclic interval cover. Thus the ratio could approach d/2 at fixed d and fixed q. Verify the closest literature and all rank definitions before submitting.
