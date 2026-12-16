# Worst-case matrix trace reconstruction

Status: open

## Question

Reconstruct an arbitrary n by n binary matrix from independent traces formed by deleting each row and each column independently at a fixed deletion probability. Seek a quasipolynomial sample bound. [Zhong and Zhang, Theorem 1.1](https://arxiv.org/abs/2407.11795) prove an upper bound exp(Õ(n^(3/7))). The [quasipolynomial linear theorem](https://arxiv.org/abs/2607.04073) uses one deletion mask.

## Plan

Argument to test. Find a bounded scalar column statistic distinguishing the first unequal row. Apply a latest-anchor induction along the row direction using the scalar as a symbol. Track the polynomial degree and coefficient cost through the row inverse. Each monomial then needs the expectation of a product of column statistics over the same surviving columns. Try a joint triangular inverse with the angular parameter and damping reduced by a polylogarithmic factor. Independent column masks on different rows would change the channel and cannot be assumed.

## Progress

Literature search. The closest unrestricted matrix bound found is Zhong and Zhang, also published in Combinatorics, Probability and Computing in 2026. OpenAlex rate limited the registry search.

Lean, checked locally. The scalar triangular states, deletion and inverse now work over arbitrary alphabets. The frequency induction allows any extra restriction on marks closed under its operations. The matrix law deletes from an ordered list of column indices and then deletes rows. It reveals just the surviving rows restricted to those columns. Applying the column inverse at visible width and then the row inverse is unbiased. The no-row case is constant for every hidden width.

Lean, checked locally. A row state can carry column states as its constant coefficients, all evaluated on a common list of indices. Under products, both the row and column ranks add. Applying a normalized column inverse at a fixed width recovers a scalar row state. The resulting two-axis inverse costs at most the product of the two rank bounds. This avoids explicit polynomial expansion.

Next, prove this class is preserved in the latest-anchor induction and budget for a small initial scalar gap. Use the reduced aperture from the circular reconstruction proof on the inner dimension.
