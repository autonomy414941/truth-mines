# Uniform zero exclusion for symmetric powers against tensor products

[Statement](Statement.lean) and [proof](Solution.lean) of
`TruthMines.Results.SymmetricTensor.symmetricTensor`, Theorem 2
of the [paper](../../../papers/symmetric-tensor/main.tex).

For the trace polynomials $V_0(t)=1, V_1(t)=t$ and
$V_{n+2}(t)=tV_{n+1}(t)-V_n(t)$, put
$P=V_m(a)^2$, $Q=V_n(b)^2 V_l(c)^2$ and $A=b^2+c^2-2$.
The indices $m\ge1$ and $n,l\ge0$ are arbitrary. Suppose $z^2\le PQ$
and suppose the real logarithmic derivatives in (4) admit expansions
with these traces and common nonnegative weights. Then the function
representing $z$ has no real zero on $[-10^{-18}/L,0]$.

The definition `System` specifies all functions and budgets required.
It uses the disk and the notion of representation from
[EulerHalfDisk](../../Core/NumberTheory/Analytic/DirichletZeros/EulerHalfDisk.lean). Only $z$, the diagonal $Q$,
the even characters $U_j=V_{2j}(a)$ and products $AU_j$ are needed.
The companion representing $AU_j$ has no pole. The growth cost of each
$U_j$ and $AU_j$ is $L/(m+1)$. The functions may vanish on or to the
left of the Euler boundary in the hypotheses.

## Number-theoretic application

Use $w=200(s-1)$ after moving the height into the twist. Theorem 1
in the paper gives the effective logarithmic region without any
exceptional zero for the completed Rankin–Selberg function of an
arbitrary symmetric power of a non-CM regular Hilbert cusp form
against one of the following partners.

* A symmetric power of any positive degree of another such form.
* A cuspidal symmetric power through the fourth of a general
  non-dihedral degree-two cusp form, including Maaß forms.
* A cuspidal tensor transfer of two degree-two cusp forms, where
  the second can also be replaced by its symmetric square.

Assume the original degree-two forms are non-dihedral and pairwise
twist-inequivalent. All degrees, conductors, the unitary Hecke twist
and the height vary together. The field is fixed and totally real.
Section 4 uses the known transfer, conductor and growth theorems to
verify the analytic hypotheses on paper. These automorphic inputs
are outside the Lean claim.

[Thorner, IMRN 2025, Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/2404.06482v2)
have two regular algebraic inputs, with a ray class twist apart
from a vertical shift. The general-level conductor term there is
quartic in the larger degree. Here the coefficient of the original
logarithmic conductor is quadratic, and the coefficient of the
logarithmic twist and height is the product of the degrees.
[Thorner–Zhao, Theorem 1.3](https://arxiv.org/abs/2601.04189v1)
and [Zhao](https://arxiv.org/abs/2508.06423v3) cover several small
degrees. The present region applies also when $m$ is arbitrarily
large and the second side has a nonalgebraic input.

## Proof map

* `Characters` telescopes the multiplication law and proves the
  endpoint formula (10). `Point` derives the real character inequality
  for arbitrary inputs by an invariant of the recurrence.
* `Pair` and `Window` sum over intervals of characters. The Lean proof
  uses fourteen of the sixteen ordered products for both high indices
  uniformly in $m$. Even this weaker count suffices.
* `Weights` and `Margin` bound the weighted terms and prove a strict
  contradiction for every positive average obeying the required bounds.
* `Sample` applies the shared Core `EulerHalfDisk` disk bounds. Finite partial
  sums give the positive averages simultaneously for all required
  characters. `Solution` sets the sampling point and assembles the proof.

[Witness.lean](../../../papers/symmetric-tensor/Witness.lean)
checks an independent realization for **every** triple of exponents.
A finite trigonometric quadrature gives the required moments,
with $z^2=PQ$ at every index and the nonconstant target $w+7$.
The proof imports only the statement and Mathlib.
[check.py](../../../papers/symmetric-tensor/check.py) gives additional
symbolic and rational tests. No finite test is used for the general theorem.
