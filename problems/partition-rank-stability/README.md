# Partition rank over imperfect fields

Status: open

## Target

Characterize the fields admitting a uniform comparison of partition rank with partition rank over the algebraic closure, for each fixed order d≥3. This is the field-by-field version of [Adiprasito–Kazhdan–Ziegler Conjecture 1.7](https://arxiv.org/pdf/2102.03659#page=3). [Chen and Ye](https://arxiv.org/pdf/2605.04859#page=13) prove stability over perfect infinite fields, with the [finite field case](https://arxiv.org/pdf/2611.30721v2#page=16) completing perfect fields. The earlier inseparable-slice-rank work concerned three factors and cubic-strength-stability concerned cubics. General partition terms can split into two blocks of size greater than one.

## Plan

Argument to test. Obtain a uniform comparison over each simple extension of an infinite field by interpolating a direct sum of copies of the input tensor in the extension multiplication and proving weak additivity through rational parametrizations. For a partition decomposition, orient the cuts away from one distinguished output. Solve the resulting scalar equations by pivoting sequentially in the last variable of each cut. Project the rational chart onto an inexpensive block and extract the full multilinear coefficient. Use a tower controlled by the number of generators over p-th powers. Conversely use the multiplication tensor of a purely inseparable field and choose nonzero inputs one at a time to kill any short decomposition. After scalar extension truncate by total degree. This plan has not yet been machine checked.

## Progress

Lean checked the positive comparison for n+1 slots over an infinite field of positive characteristic p with r generators over the p-th powers. The factor is 2^n n^(r+1). The argument was improved by composing the interpolation weights across the whole tower before extracting a partition decomposition. A common denominator raised to the p-th power lets all mixed derivatives land on the translated tensor. The remaining task is the converse over every infinite-imperfection field, using a multiplication tensor.

Lean checked both directions for partition rank, including the fixed rational-function field witness for each prime. The next step is a formal bridge to the exact Schmidt definition in Adiprasito–Kazhdan–Ziegler Definition 1.1. It allows arbitrary lower-degree polynomial products. The partition version of the question is as stated by Chen–Ye Conjecture 1.3. Additional prior art is [Baily–Lampert Theorem 2.3](https://arxiv.org/pdf/2410.00248v3#page=4), which handles infinite fields of finite absolute transcendence degree.
