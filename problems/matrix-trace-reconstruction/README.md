# Worst-case matrix trace reconstruction

Status: open

## Question

Reconstruct an arbitrary n by n binary matrix from independent traces formed by deleting each row and each column independently at a fixed deletion probability. Seek a quasipolynomial sample bound. [Zhong and Zhang, Theorem 1.1](https://arxiv.org/abs/2407.11795) prove an upper bound exp(Õ(n^(3/7))). The [quasipolynomial linear theorem](https://arxiv.org/abs/2607.04073) uses one deletion mask.

## Plan

Argument to test. Find a bounded scalar column statistic distinguishing the first unequal row. Apply a latest-anchor induction along the row direction using the scalar as a symbol. Track the polynomial degree and coefficient cost through the row inverse. Each monomial then needs the expectation of a product of column statistics over the same surviving columns. Try a joint triangular inverse with the angular parameter and damping reduced by a polylogarithmic factor. Independent column masks on different rows would change the channel and cannot be assumed.

## Progress

Literature and prior-art search in progress.
