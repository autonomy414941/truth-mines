# Fixed elementary symmetric coefficients of a sum of normal matrices

Merikoski and Virtanen's conjecture (Eₘ) asserts that the elementary symmetric
function of order *m* of the eigenvalues of a sum of two normal matrices lies
in the convex hull of the results of all eigenvalue matchings.
For **every fixed m ≥ 4** we give an exact counterexample in dimension
**n = m+1**. Together with the literature for degrees one through three, this
classifies which fixed coefficients have the conjectured containment in all
dimensions. It does not settle the classical Marcus–de Oliveira determinant
conjecture, which is *m=n*.

The uniform Lean theorem is [`allHigherFixedOrdersFail`](AllOrdersCounterexample.lean).
See [the construction and verification](ALL_ORDERS.md). The smallest instance
also has the separate explicit proof below.

## Explicit separating example

Take the Gaussian-integer spectra, in order,

- `a = (67−34i, 33−46i, 39−24i, 71+6i, −40+112i)`;
- `b = (8+18i, −10−20i, −6−8i, 6−8i, 9−99i)`.

Use the real orthogonal matrix

```text
    [ 1 -4 -4 -4  0 ]
    [ 4  1 -4  4  0 ]
U = [ 4  4  1 -4  0 ] / 7.
    [ 4 -4  4  1  0 ]
    [ 0  0  0  0  7 ]
```

Let `C = diag(a) + U diag(b) Uᵀ`. Its characteristic polynomial has first-degree
coefficient `(8071804633 + 39216996412 i)/2401`.
The real functional `z ↦ Re((−19+15i)z)` takes the value
`−741619234207/2401` on this coefficient. Its largest value over the
120 permutations is `−309144007`; the strict gap is `635526600/2401`.

The formal target uses the actual matrix characteristic polynomial, a unitary
change of basis, and the real convex hull of the 120 scalar fourth elementary
symmetric functions. The Lean theorem [`not_fourthCoefficientConjectureFive`](Counterexample.lean)
negates this statement without extra hypotheses. The formal witness uses both
spectra multiplied by 49 to clear matrix denominators. Kernel reduction
checks the integer determinant evaluations and all injective five-tuples. A
monic-quintic interpolation identity identifies the actual characteristic
coefficient; convexity of the real half-plane finishes the proof. The scaled
separation margin is 1525899366600. No external certificate is used.

## Relation to earlier results

- [Merikoski and Virtanen (1992), pp. 193–198](https://dml.cz/handle/10338.dmlcz/128332):
  original (Eₘ) and proof for *m=2,3*.
- [Drury and Cload (1992), pp. 105–109](https://www.sciencedirect.com/science/article/pii/0024379592903196):
  their order-four counterexample needs a functional of **three** polynomial
  coefficients. On p. 106 they distinguish the single-coefficient question and
  report that their search did not find a counterexample for *(4,5)*.
  The four-dimensional block above is modeled on their polynomial separator;
  the fifth slot and the scalar fourth-coefficient separation are essential.
