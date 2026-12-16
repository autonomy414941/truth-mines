# Sharp bias versus geometric rank

Status: open

[Chen–Zhao §7.3](https://arxiv.org/pdf/2607.21015#page=15) ask whether analytic and geometric rank admit order-independent comparisons. The diagonal over the binary field already disproves uniformity in one direction. Aim for the sharp dependence in that direction, starting with trilinear forms.

Argument to test. For a finite-field matrix space M(x) of geometric rank r, seek E binom(r−min(rank M(x),r),k) ≤ binom(r,k)q^(−k) for every k. This would give sharp bias ≤ (1−(1−1/q)²)^r, attained by diagonal matrices. Project to r rows and r−k+1 columns over an extension. A generic projection has expected codimension k for the maximal-minor ideal. Its degree should be binom(r,k) and its multiplicities at the ground-field points at least the target binomials. Aim to obtain the weighted point count directly by interpolation or a finite module rank bound. No complete proof checked yet.
