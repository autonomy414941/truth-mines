---
status: obstructed
---

# Grothendieck–Katz p-curvature conjecture

The conjecture asks whether zero $p$-curvature at almost every prime of good reduction forces an algebraic flat connection over a number field to have finite monodromy. The investigation below fixes a rank-two Fuchsian family over $\mathbb Q(x)$. It identifies its finite-monodromy member and rules out deciding finite monodromy from the fixed local conjugacy classes and a finite number of modular reductions, even when the reductions are chosen adaptively. The remaining arithmetic question for the family is whether a fixed nonzero rational accessory parameter can pass at almost every prime.

## Sources checked on 2026-12-05

- [Bostan–Caruso–Roques, §§3.2–3.3](https://arxiv.org/abs/2304.05061v2) give the rational-solution criterion in characteristic $p$, the Ore divisibility test, and the scope of the known cases. Their Lamé example includes a classical result in the integer-parameter case. [Patel–Shankar–Whang, Theorem 1.1](https://arxiv.org/abs/1811.04538v3) prove the rank-two conjecture on generic curves. Their generic-curve hypothesis gives no conclusion for a prescribed harmonic four-point configuration.
- [Esnault–Groechenig, Definition 2.2 and Theorem 3.1](https://arxiv.org/abs/2606.16873v1) use uniqueness of a tangent-space dimension in the moduli space with fixed local conjugacy classes. [Lam–Litt](https://arxiv.org/abs/2501.13175v1) prove integrality-to-algebraicity results for Picard–Fuchs initial data, including isomonodromy equations. [Their work on non-abelian cohomology](https://arxiv.org/abs/2601.07933v1) addresses the isomonodromy foliation. [Grabowski](https://arxiv.org/abs/2609.00974v1) treats vector fields whose rational coefficients separate variables.
- [Movasati, Proposition 1.2 and §2.4](https://arxiv.org/abs/2502.19988v2) give a Lamé example with zero $5$-curvature ($A_5 \equiv 0 \pmod 5$) whose higher curvature fails the divisibility condition at order $25$ ($A_{25} \not\equiv 0 \pmod{5^6}$), and investigate the frequency of zero curvature in Lamé families. Proposition 1.1 derives higher divisibility from almost-everywhere vanishing, conditional on the Grothendieck–Katz conjecture for the equation. Congruence at finitely many prescribed prime powers, as used below, addresses a different hypothesis.
- The ten-venue search used “Grothendieck Katz p-curvature conjecture”, “Grothendieck p-curvature Heun Lame”, and “vanishing p-curvature finite monodromy”. All venues returned results or empty responses successfully. Direct [Hexagon](https://hexagonmath.org/) searches for curvature, Grothendieck, and Heun yielded no relevant proof. [Leggett's Zenodo deposit, §3](https://doi.org/10.5281/zenodo.17363839) sketches a coherent-duality criterion and leaves the comparison from reduction to algebraicity to be established. The [AIignment repository](https://github.com/AIignment/grothendieckkatz-p-curvature-conjecture) is a research intake. The patch in [lefttosolve #177549](https://github.com/lefttosolve2/open-math-agents/pull/177549) supplies a formulation and special-case interface. Neither supplies a higher-rank proof. The searches give a partial view of the literature.

## A fixed local type with arbitrarily long finite-prime agreement

Put $D=x(x^2-1)$ and consider $y''+Q_qy=0$, where
$$
Q_q=\frac{(21/100)x^4+(361/900)x^2+5/36}{D^2}+\frac{q}{D}.
$$
The singular points are $0,1,-1,\infty$ for every $q\in\mathbb Q$. The local exponent gaps in that order are $2/3,1/2,1/2,2/5$. The exponents at the finite poles are $(1\pm\delta_i)/2$ and those in the coordinate $1/x$ at infinity are $(-1\pm\delta_\infty)/2$. All gaps are nonintegral, so the local conjugacy classes in $\mathrm{SL}_2(\mathbb C)$ are independent of $q$.

**Finite monodromy occurs exactly at $q=0$.** First, an invariant solution line would give a single-valued logarithmic differential $dy/y$, meromorphic on the sphere. Its residues at the poles are the chosen local exponents. A nonzero solution is holomorphic at every ordinary point, contributing only nonnegative integers from its zeros. However,
$$
1\pm\tfrac13\pm\tfrac14\pm\tfrac14\pm\tfrac15
$$
is never integral, as is seen by multiplying by $60$ and reducing modulo $3$. The residue theorem therefore proves irreducibility.

Let $w$ be the ratio of independent solutions, so $\{w,x\}=2Q_q$, where braces denote the Schwarzian derivative. At an ordinary point $w$ is unramified by the Wronskian. At a puncture of gap $\delta$ the local Schwarz map in a Möbius coordinate is $z^\delta$ times a holomorphic unit. If the projective monodromy group is finite, compose $w$ with its quotient map to obtain a rational function $R(x)$ of degree $d$. Any puncture over a cone value of order $m$ has ramification index $m\delta$. Other preimages of a cone value have index $m$. Every puncture lies over a cone value, and all other values are unramified. Counting the points in the three fibres and applying Riemann–Hurwitz gives
$$
d\biggl(\sum_{\text{cone values}}\frac1m-1\biggr)
   =\sum_{\text{punctures}}\delta-2=\frac1{15}.
$$
Irreducibility excludes the cyclic case, and the order-five local monodromy excludes the tetrahedral and octahedral cases. The dihedral case $(2,2,m)$ would give $d=m/15$, while the index over $x=0$ would be $2m/3>d$. For the icosahedral case $(3,2,5)$, $d=2$. Normalize the cone values for orders $3,2,5$ to $0,1,\infty$. The double zero at $0$, double pole at $\infty$, and $R(1)=1$ force $R=x^2$.

The inverse branches of the normalized quotient map differ by Möbius transformations. Half their Schwarzian is rational, with double-pole coefficients given by the gaps $1/3,1/2,1/5$, and regular-singular growth at infinity. This determines
$$
Q_*(t)=\frac{2}{9t^2}+\frac{3}{16(t-1)^2}-\frac{611}{3600t(t-1)}.
$$
The chain rule gives $Q_q=4x^2Q_*(x^2)-3/(4x^2)=Q_0$, hence $q=0$. This is a quadratic hypergeometric pullback of the type studied by [Vidūnas–Filipuk](https://arxiv.org/abs/1204.2730).

**The monodromy at $q\ne0$ is Zariski dense in $\mathrm{SL}_2$.** An infinite irreducible proper algebraic subgroup of $\mathrm{SL}_2$ lies in the normalizer of a torus. Indeed its connected component is either a torus or fixes a unique line, in which case the entire subgroup fixes that line. In the torus-normalizer case, the odd-order projective generators at $0$ and $\infty$ project trivially to the quotient of order two. Both generators at $1$ and $-1$ must project nontrivially, since their product has trivial image and all four generators lying in the torus would give an invariant line. The corresponding two-sheeted compactification branches at $1$ and $-1$ and has genus zero. Choose a coordinate $w$ in which the torus acts by multiplication. Then $dw/w$ descends to a meromorphic differential on this cover. It has simple poles at the two lifts of each of $0$ and $\infty$, since the local projective rotations fix $0,\infty$ in the $w$-coordinate. At the branch points above $1,-1$ the gap doubles to $1$, so $w$ is unramified there. At every point where $w$ is unramified, $dw/w$ is either nonzero or has a simple pole. The differential has at least four simple poles and no zeros, contradicting the canonical degree $-2$.

**Zero $p$-curvature at the seed for every $p>5$.** Write $F=w(w^{10}+11w^5-1)$ and $H=-(w^{20}+1)+228(w^{15}-w^5)-494w^{10}$. For Klein's invariant $t=H^3/(1728F^5)$, the integer identity checked below gives
$$
\{t,w\}+2(t')^2 Q_*(t)=0 .
$$
The invariant is given in [Doyle–McMullen, appendix](https://math.dartmouth.edu/~doyle/docs/icos/icos.pdf#page=22). In characteristic zero or $p>5$, $t$ has a pole of order five at $w=0$, so $dt/dw\ne0$. Base change along $t=x^2$ yields a separable algebraic extension containing $w$ with $\{w,x\}=2Q_0$. The solutions $(w')^{-1/2}$ and $w(w')^{-1/2}$ span after a further separable square-root extension. In characteristic $p$, $\partial_x^p$ is a derivation and vanishes on $\mathbb F_p(x)$, so it vanishes on the separable extension as well. The two independent horizontal solutions imply zero $p$-curvature. In characteristic zero the same construction gives a full basis of algebraic solutions, proving finite monodromy at $q=0$.

For any finite set $P$ of primes $>5$, take $q=\prod_{p\in P}p$. The equation has a model over $\mathbb Z[1/30]$ on the four-punctured sphere, agrees with $q=0$ modulo every prime in $P$, and has dense complex monodromy. Taking higher powers of individual primes in the product gives agreement modulo any prescribed powers. This applies even if a finite test chooses its primes successively from local type and previous reductions, by taking the set queried on the seed.

The example also gives a lower bound for initial-prime tests with a height cap. For any fixed $0<\varepsilon<1$ and all sufficiently large $H$, take the product of the primes $5<p\le (1-\varepsilon)\log H$. The prime number theorem bounds the product by $H$. Thus even among integer parameters of absolute value at most $H$, vanishing at every good prime up to $(1-\varepsilon)\log H$ does not certify finite monodromy.

## Limits of the routes tested

**Generic and rigid cases.** The four noncentral semisimple conjugacy classes each have dimension two. On the product-one locus, the trace-pairing annihilator of the derivative of multiplication is the common infinitesimal centralizer. It vanishes at the irreducible points, so the product constraint removes three dimensions. The conjugation quotient removes three more, since the stabilizer is the center. The tangent dimension is thus two at every irreducible point. The finite member and any dense member give distinct points, so none of these points is privileged. Here fixing determinant is redundant, since the local loops generate and all have determinant one.

**Modular exclusion.** The exact replay below finds only the zero residue modulo $7$ and several nonzero residues modulo $13$, $31$, and $79$. It also gives a prime with a nonzero vanishing residue in each of the 16 residue classes coprime to $60$, the least common denominator of the local exponents. In the class $23$, for example, $q=133$ has zero curvature modulo $563$, and $q=406$ has zero curvature modulo $1163$. This rules out a uniform singleton filter on any entire residue class modulo $60$. Infinitely many singleton primes, with or without a progression, would still suffice for the family, since a nonzero rational numerator has finitely many prime divisors.

A second way to compute the modular filter uses a scalar gauge. Over $\mathbb F_p(x)$, for $p>5$, take $a\in\{1/6,5/6\}$ and $b\in\{1/4,3/4\}$, viewed as residues and lifted to integer exponents. Set $y=x^a(x^2-1)^b u$ and $R=a+2b$. The equation for $u$ is
$$
 D u'' + (2R x^2-2a)u' + \bigl((R(R-1)+21/100)x+q\bigr)u=0.
$$
The choices of $a,b$ cancel the double poles in $h''/h+Q_q$ for $h=x^a(x^2-1)^b$. Its remaining numerator after multiplication by $D$ is linear, with the constant $q$ and leading term read at infinity. On the basis $1,x,\ldots,x^{p-1}$ over $\mathbb F_p(T)$ with $T=x^p$, this operator has diagonal $q$ and the column for $x^j$ contributes $-j(j-1+2a)$ to $x^{j-1}$ and $j(j-1+2R)+R(R-1)+21/100$ to $x^{j+1}$. Only the latter contribution for $j=p-1$ involves $T$. Zero curvature is equivalent to nullity two. The relevant minors are affine in $T$, so their vanishing can be tested at $T=0,1$.

At $T=0$, the missing coefficient from $x^c$ to $x^{c-1}$ at $c=1-2a\pmod p$ makes the matrix block lower triangular with two diagonal blocks. Within each block all the superdiagonal entries are nonzero, so each has nullity at most one. Nullity two of the full matrix therefore requires both diagonal determinants to vanish. This reduces the candidates to common roots of two monic continuants of degrees $c$ and $p-c$. The degrees grow with $p$, and the example at $1163$ shows that excluding their nonzero common roots for the whole progression cannot work.

**Uniform local analytic estimates.** Fix a prime $\ell>5$ with $v_\ell(q)=-h<0$ and use the ordinary point $x=2$. For the solution with $(y(2),y'(2))=(1,0)$, $y^{(n)}(2)$ is a polynomial in $q$ over $\mathbb Z_\ell$ of degree at most $\lfloor n/2\rfloor$. This follows from Leibniz's rule and $y''=-Q_qy$. In the step computing $y^{(2k)}(2)$, only the term $-Q_q(2)y^{(2k-2)}(2)$ can have degree $k$. The leading coefficient is therefore $(-1/D(2))^k$, an $\ell$-adic unit. This gives $v_\ell(y^{(2k)}(2))=-hk$ and $v_\ell(y^{(2k+1)}(2))\ge-hk$. Dividing by $n!$ and applying Legendre's formula gives the exact ordinary Taylor radius
$$
\ell^{-h/2-1/(\ell-1)} .
$$
Taking $q=\prod_{p\in P}p/\ell^h$ for $\ell\notin P$ preserves the finite-prime agreement and makes this radius arbitrarily small. This is a bound at one coordinate and one initial condition. It does not bound the supremum over allowable uniformizations, and gives no counterexample to the all-place convergence criteria in [Tang, §§2–3](https://arxiv.org/abs/1412.7875v2).

## Exact replay

Run the Python block with `python3 -E -B -O`. The two negative controls `--wrong-invariant` and `--wrong-vanishing` must exit nonzero. For the first check, write $t=U/V$, $S=U-V$, $J=U'V-UV'$, $L=J'V-2JV'$, and $P=JV$. Then $t''/t'=L/P$, and clearing denominators in $\{t,w\}+2(t')^2Q_*(t)$ gives the polynomial evaluated in the checker.

For the second check put $N=D^2Q_q$ and write $\partial_x^k y=A_ky/D^k+B_ky'/D^{k-1}$. Differentiating and replacing $y''$ by $-Q_qy$ gives
$$
 A_{k+1}=DA_k'-kD'A_k-NB_k,\qquad
 B_{k+1}=A_k+DB_k'-(k-1)D'B_k.
$$
The initial pair is $(0,1)$. By Cartier's lemma, zero $p$-curvature is equivalent to the differential operator right-dividing $\partial_x^p$. This is precisely $A_p=B_p=0$.

```python
from argparse import ArgumentParser
from math import gcd, isqrt, prod


def term(degree, coefficient):
    return [0] * degree + [coefficient]


def add(*terms):
    value = [0] * max(map(len, terms))
    for polynomial in terms:
        for i, coefficient in enumerate(polynomial):
            value[i] += coefficient
    return value


def scale(polynomial, coefficient):
    return [coefficient * entry for entry in polynomial]


def multiply(*factors):
    value = [1]
    for factor in factors:
        result = [0] * (len(value) + len(factor) - 1)
        for i, a in enumerate(value):
            if a:
                for j, b in enumerate(factor):
                    result[i + j] += a * b
        value = result
    return value


def derivative(polynomial):
    return [i * entry for i, entry in enumerate(polynomial) if i] or [0]


def check_schwarzian(wrong_invariant):
    f = add(term(11, 1), term(6, 11 + wrong_invariant), term(1, -1))
    h = add(term(20, -1), term(15, 228), term(10, -494), term(5, -228), [-1])
    u = multiply(h, h, h)
    v = scale(multiply(f, f, f, f, f), 1728)
    s = add(u, scale(v, -1))
    j = add(multiply(derivative(u), v), scale(multiply(u, derivative(v)), -1))
    numerator = add(multiply(derivative(j), v), scale(multiply(j, derivative(v)), -2))
    denominator = multiply(j, v)
    difference = add(multiply(derivative(numerator), denominator),
                     scale(multiply(numerator, derivative(denominator)), -1))
    left = multiply(add(scale(difference, 2),
                        scale(multiply(numerator, numerator), -1)), u, u, s, s)
    right = multiply(j, j, j, j, add(scale(multiply(s, s), 800),
                                    scale(multiply(u, u), 675),
                                    scale(multiply(u, s), -611)))
    if any(add(scale(left, 900), right)):
        raise SystemExit("Schwarzian identity failed")


def zero_curvature(p, q):
    d = [0, -1, 0, 1]
    n = [
        5 * pow(36, -1, p) % p,
        -q,
        361 * pow(900, -1, p) % p,
        q,
        21 * pow(100, -1, p) % p,
    ]
    a, b = [0], [1]
    for k in range(1, p):
        new_a = add(multiply(d, derivative(a)),
                    scale(multiply(derivative(d), a), -k),
                    scale(multiply(n, b), -1))
        new_b = add(a, multiply(d, derivative(b)),
                    scale(multiply(derivative(d), b), 1 - k))
        a, b = ([x % p for x in polynomial] for polynomial in (new_a, new_b))
    return not any(a) and not any(b)


def main():
    parser = ArgumentParser()
    controls = parser.add_mutually_exclusive_group()
    controls.add_argument("--wrong-invariant", action="store_true")
    controls.add_argument("--wrong-vanishing", action="store_true")
    options = parser.parse_args()
    check_schwarzian(options.wrong_invariant)
    rows = {
        7: [0],
        13: [0, 1, 4, 9] if options.wrong_vanishing else [0, 4, 9],
        31: [0, 14, 17],
        79: [0, 2, 8, 25, 54, 71, 77],
    }
    for p, expected in rows.items():
        observed = [q for q in range(p) if zero_curvature(p, q)]
        if observed != expected:
            raise SystemExit(f"p={p}: expected {expected}, got {observed}")
        print(p, observed)
    witnesses = [
        (421, 176), (127, 45), (191, 26), (13, 4),
        (137, 42), (79, 2), (563, 133), (149, 12),
        (31, 14), (37, 4), (41, 12), (43, 14),
        (107, 48), (349, 17), (293, 63), (59, 23),
    ]
    if {p % 60 for p, _ in witnesses} != {r for r in range(60) if gcd(r, 60) == 1}:
        raise SystemExit("missing residue class modulo 60")
    for p, q in [*witnesses, (1163, 406)]:
        if p <= 5 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise SystemExit(f"p={p} is not a prime greater than 5")
        if not 0 < q < p or not zero_curvature(p, q):
            raise SystemExit(f"nonzero vanishing residue failed at p={p}, q={q}")
    print("Nonzero vanishing residues verified in all 16 classes modulo 60")
    test_parameter = prod(rows)
    if not all(zero_curvature(p, test_parameter % p) for p in rows):
        raise SystemExit("finite-prime example failed")
    print("Schwarzian identity and finite-prime examples verified")


if __name__ == "__main__":
    main()
```
