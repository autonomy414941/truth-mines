# Sub-Weyl bounds for powers of a real quadratic Hecke character

[Formal statement](Statement.lean) and [proof](Solution.lean) of
`TruthMines.Results.SubWeyl.quadraticSubWeyl`.
The [manuscript](../../../papers/sub-weyl/main.tex) gives the proof on paper.
The [arithmetic check](../../../papers/sub-weyl/Witness.lean) specializes the
theorem to an explicit exponent using only the public result.

## Result

In $K=\mathbb Q(\sqrt2)$ put $u=1+\sqrt2$, $c=\pi/\log u$. Write $z'$
for the conjugate of $z$. The theorem constructs the unramified character
$\psi((z))=\exp(ic\log|z/z'|)$ of integral ideals. Two ideals of norm
seven distinguish every positive power. Thus the powers remain distinct
modulo arbitrary twists by the norm.

For each nonzero integer $j$ the series over **all nonzero integral ideals**

$$
 L_j(s)=\sum_I \psi(I)^j [\mathbb Z[\sqrt2]:I]^{-s}
$$

converges absolutely for $\Re s>1$ and continues to an entire function.
For all such $j$ and all real $t$ the same constant works in

$$
 |L_j(1/2+it)|\ll_{w,\varepsilon}
 \big((2+|cj-t|)(2+|-cj-t|)\big)^{(k+l)/2-1/4+\varepsilon}
$$

for any fixed word $w$ in the classical $A,B$ processes applied to
$(0,1)$, giving $(k,l)$. This includes $t=\pm cj$ and the full
transition range. There is no hypothesis on zeros or exponential sums.

The numerical pairs are classical. The Phillips word gives
$229/1392=1/6-1/464$. A longer explicit word gives
$335509/2039436<229/1392$. This improves the **individual hybrid**
Weyl exponent $1/6$ on this infinite nonalgebraic family. See
[Söhne, p. 227](https://doi.org/10.1006/jnth.1997.2167) in the
formulation of [Wu, p. 3](https://arxiv.org/abs/1604.08551v6), and
[Balkanova, Frolenkov and Wu, Theorem 1.1](https://arxiv.org/abs/2108.12283v5)
for the cube-free level Weyl bound over totally real fields.
[Milićević, Theorems 1–2 and §6](https://arxiv.org/abs/1407.4100v1)
gives the classical exponent-pair range for Dirichlet characters in a
prime-power aspect. Here the two real frequencies can vary independently
in the lattice estimate and the lattice couples both real coordinates.
The field and finite conductor are fixed. No critical-line zero statement
is claimed.

## Reading the formal statement

* [Integers](Statement/Integers.lean) uses
  `QuadraticAlgebra ℤ 2 0`, the ring with basis $1,X$ and $X^2=2$,
  its two real evaluations and Mathlib's `Submodule.cardQuot` for the
  index. The elementary identification with the full ring of integers
  is recalled in §2 of the manuscript.
* [Exponents](Statement/Exponents.lean) defines the two rational maps
  and the evaluation of a finite word. The empty word starts at $(0,1)$.
* The character in the claim is a multiplicative map with zero on the
  ideal monoid. Its value on **every** nonzero principal ideal is
  prescribed. All ideals in this ring are proved principal.
  `HasSum` over a countable set in $\mathbb C$ is unconditional
  convergence and in particular absolute convergence. The single
  witness $L$ is chosen before the word, loss and bound.

## Proof map

* `Radical`, `Euclidean`, `Fundamental`, `IdealCharacter`, `Seven`
  prove the embedding formulas, norm division, uniqueness of the
  positive generator in $[1/u,1)$, multiplicativity and the separation
  at the two primes above seven.
* `Box`, `Supply`, `Shift`, `Difference` count lattice points,
  construct simultaneous shifts and prove the two-sided control on the
  total frequency left after differencing. The lower bound uses the
  integral norm of a single nonzero difference.
* `Poisson`, `Precision`, `Dual`, `Program` prove the dual estimate
  and organize induction on the word. `Family` through `Active` verify
  the local input, including smooth stationary integrals by integration
  by parts, rapid decay outside the critical band, and closure under
  shifts. At an inactive place the Fourier transform is truncated using
  the Schwartz bounds.
* `Mix`, `Origin`, `Centered`, `Power`, `Uniform` handle the
  logarithmic phases and the frequency zero separately. Both the
  volume and the two frequencies are unrestricted. The final estimate
  includes a summable gain in the volume for each positive loss.
* `Shape` through `Correction` remove the apparent poles in the
  geometric sum by subtracting two Mellin identities. `Normal` and
  `Critical` control the entire function. `Absolute`, `Restore`,
  `Action`, `Identify` and `Ideals` recover the original absolutely
  convergent ideal series and account for both signs exactly.
