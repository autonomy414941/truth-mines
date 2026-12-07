# Sources and verification

## Comparison with primary texts

| Source | Result used for comparison | What the present calculation adds |
| --- | --- | --- |
| [René Schoof, *Class numbers of real cyclotomic fields of prime conductor*, §2](https://reneschoof.github.io/realcyc.pdf) | The circular-unit lattice is the augmentation representation and its index is the real class number. Lemma 2.1 gives injectivity after adjoining roots of unity for odd powers. Theorem 2.2 uses Frobenius functionals at degree-one auxiliary primes for every prime-power modulus. | Holding the ideal class of the contraction at the identity imposes a specific annihilator. Equations (2) and (5) determine its symbol distribution and its kernel at every level. |
| [Norikata Nakagoshi, *On the unramified extensions of the prime cyclotomic number field and its quadratic extensions*, §3, Theorem 1 and Table 1](https://doi.org/10.1017/S0027763000001598) | A Bernoulli divisibility condition characterizes unramifiedness of a specified first circular radical. Under Vandiver the radical in the unramified case has degree $p$. The table already includes the irregular index 32 at 37. | Equation (3) accounts for all real circular-unit radical lines in the maximal unramified subfield, including lines whose first appearance is delayed by global divisibility. Equation (4) recovers the character indices from these appearances and the local depths. |
| [D. C. Marshall, *Greenberg’s conjecture and cyclotomic towers*, p. 12](https://www.impan.pl/shop/en/publication/transaction/download/product/83108#page=12) and [Lawrence C. Washington, *Units of irregular cyclotomic fields*, Theorem 1](https://doi.org/10.1215/ijm/1256047937) | Marshall records the character index of the circular units in the local units as $p^{v_p(L_p(1,\omega^i))}$. Washington gives finiteness, interpolation, and the valuation in terms of Bernoulli numbers. | These results identify the classical local input $b_\chi$ and its first digit. The principal-prime restriction uses that input together with the global depth $s_\chi$. |
| [Georges Gras, *Test of Vandiver’s conjecture with Gauss sums*, Remark 4.11](https://arxiv.org/pdf/1808.03443) | In the conductor-37 discussion Gras explicitly identifies a locally $p$th-power circular generator whose first radical lies in the reflected character of the $p$-Hilbert class field. Triviality of its first symbol on principal ideals follows. | The higher conditional law, the explicit principal prime realizing its second symbol, and the matching marginal laws for a pair of integral units concern the information left after this first-symbol obstruction. |
| [Georges Gras, *The $p$-adic Kummer–Leopoldt constant*, Theorems 2.1 and 3.1](https://arxiv.org/pdf/1701.06857) | The Kummer–Leopoldt constant measures the possible loss of global divisibility for units tested in the completions at $p$. | Here the observable is the distribution over auxiliary principal primes away from $p$. The two ordinary units in the example have the same local depth even when this depth is supplied separately. |
| [William Hart, David Harvey and Wilson Ong, *Irregular primes to two billion*, §§1, 7](https://arxiv.org/pdf/1605.02398) | The authors verify Vandiver for every odd prime below $2^{31}$. Their congruence test checks each irregular pair using an auxiliary residue computation. | The question here is how much information survives a restriction on the auxiliary primes. The conductor-37 computation exhibits the sharp loss using two explicit ordinary units. |
| [Pietro Sgobba, *Divisibility conditions on the order of the reductions of algebraic numbers*, introduction and Theorem 1](https://arxiv.org/pdf/2110.08911) | Densities for divisibility of the order of a reduced group can incorporate a prescribed Frobenius conjugacy condition in a finite Galois extension. | We evaluate the particular division-field intersection with an unramified extension, then compute the joint distribution of the individual circular-unit characters. |

The [opening search](opening-prior-work.md) and [focused search](prior-work.md) are the unedited outputs of two uncached searches across twelve venues. The closest primary statements above cover the unrestricted tests and the first unramified radicals. We did not locate the all-level principal-prime formula, its inverse via the first appearance of an unramified character, or the pair of explicit integral units with the same principal-prime laws in the sources inspected. The proof uses classical Kummer duality, the Hilbert class field and Chebotarev. Determining the unramified characters of the division field can itself be difficult. The inversion formula has no claimed computational complexity bound.

## Independent mathematical checks

- A blind derivation by Claude, given the splitting-restricted residue question without the manuscript or proof, identified the Frattini quotient of the unramified Galois group as the only possible source of lost symbols. Its inflation–restriction argument gave the same zero-or-one digit loss and the sharp nilpotency-class bound. It recovered the predicted conductor-37 marginal distribution without the numerical certificate.
- A separate blind derivation by Codex recovered the saturated first-radical space, the cyclotomic scalar action, and the distinction between nilpotence over the real field and over the full cyclotomic field.
- A separate arithmetic check constructed the prime-norm cubic, the finite-field witness and the control at 149. A manuscript referee independently checked the local valuations, the class-field intersection, equations (1)–(5), and the distinction between equality in distribution and pointwise equality. Its final verdict after rereading (5) and the ordinary-unit pair was **ACCEPT**.

A separate Claude Opus manuscript review confirmed the field identities, conditional distribution, and sharp nilpotence bound. It requested a clearer distinction between a structural characterization and a procedure, attribution of the local depths and first radical, and an explicit normal-closure argument. After these revisions a fresh Claude Opus review returned **ACCEPT** for equations (1)–(5), the nilpotence bound, the analytic comparison and the ordinary-unit pair. The exact numerical checks were supplied separately. The finite-field certificate realizes one allowed value. The loss of a digit at all principal primes follows from the theorem and the local computation.

Gemini also reviewed the ordinary-unit kernel and the two-unit joint distribution. It found the mathematical arguments sound and requested a typesetting correction in (5). The corrected equation and its inverse-image argument were reread by an independent referee. The text also specifies the side of multiplication for the conjugation-fixed lift and the centrality of the allowed Frobenius elements.

## Exact replay

From this directory run the two commands below. They use Python's standard library and perform their checks under optimization.

```sh
python3 -E -B -O verify_local_depth.py
python3 -E -B -O verify_principal_witness.py
```

The local checker works in the cyclotomic integer ring modulo $37^3$, with uniformizer $\pi=\zeta-1$. In the basis $1,\pi,\ldots,\pi^{35}$, the valuations of the nonzero terms in a reduced polynomial are pairwise distinct modulo 36. This determines the valuation of the sum whenever it is less than 108. For each entry the table gives the valuation of the indicated unit raised to 36 minus one.

| Unit | $\pi$-valuation | Local depth |
| --- | ---: | ---: |
| Level-two lift in character $\omega^{32}$ | 68 | 1 |
| Level-two lift in character $\omega^2$ | 2 | 0 |
| $\eta=\zeta^{18}+\zeta^{19}$ | 2 | 0 |
| $\eta^{37}$ | 38 | 1 |

A second calculation uses Bernoulli numbers. For $p=37$, $i=32,2$, set $n=ip$ and $N=p^2$. Then
$$
B_n\equiv \frac{1}{N}\sum_{a=0}^{N-1}a^n\pmod {p^3}.
$$
Indeed, Faulhaber's formula for the normalized sum starts with $B_n$. The linear term vanishes since $B_{n-1}=0$. The remaining terms contain at least $N^2$ and their coefficients have $p$-adic valuation at least $-1$, by von Staudt–Clausen and $p\nmid n+1$. Summing modulo $p^5$ and dividing by $N$ gives $B_{1184}\equiv 2p^2$ and $B_{74}\equiv105p\bmod p^3$. Washington's congruence $B_{ip}\equiv-ipL_p(1,\omega^i)\bmod p^3$ therefore gives depths $1$ and $0$ independently of arithmetic in the cyclotomic integer ring. [Washington, proof of Theorem 1](https://doi.org/10.1215/ijm/1256047937)

The referee independently obtained the same two Bernoulli residues from the recurrence for the Taylor coefficients of the tangent function.

The finite-field checker computes the norm of $\zeta^3-\zeta^2-1$ as a three-dimensional integral determinant and proves the norm prime by trial division. Its two uses of the level-one projector are independent of the cyclotomic local calculation.

| Auxiliary field and reduction of $\zeta$ | Projector and test | Result |
| --- | --- | ---: |
| $\mathbf F_{1385429}$, $\zeta\mapsto955212$ | First symbol | 1 |
| Same principal prime | Second symbol, level-two weights | 1175369 (order 37) |
| Same principal prime | Second symbol with naive level-one integer weights | 388357 |
| $\mathbf F_{149}$, $\zeta\mapsto16$ | First symbol | 67 (order 37) |

The last two rows exhibit the effect of using the wrong projector lift and a prime that detects global primitivity. The scripts certify the arithmetic example. Equidistribution and its infinite family of kernels follow from the field-theoretic proof in the [manuscript](README.md).
