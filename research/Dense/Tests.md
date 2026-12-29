# A dense example, checks and limitations

## 1. Critical equality and badly approximable rotation

Use [the extremal Kerr string](../Critical/Example.md) at mass one, changing the period of $z$ to $2\pi$. Take
$$
  S=\Lambda S_0,\quad S_0=-\partial_\varphi/2+\partial_z/\sqrt3,
   \quad T=\partial_u+S,\quad \Lambda\ge1 .
$$
On the cut this is a dense line. In the normalization of [Kunduri–Lucietti–Reall (52)–(53)](https://arxiv.org/abs/0705.4214) at zero boost, $K/c=\partial_\varphi$ and $c=1/2$. The line of $S$ is unchanged as a real direction under the scaling and the local period change. Thus the first correction has the sign already proved in [the Gram test](../Critical/Example.md). The invariant cut and affine generator may be kept fixed. In particular the leading data and their first normalized corrections are **the same** for this family. While the projected stationary field has no period on the cut, its flow still preserves the actual metric in this example.

For the character $(p,q)\in\mathbb Z^2\setminus\{0\}$ we have
$$
          n=p,\qquad m=\Lambda(-p+2q/\sqrt3).
$$
The integer $3p^2-4q^2$ is nonzero. If $|m|<1$ then $p\ne0$ and $2|q|/\sqrt3<|p|+1\le2|p|$. Thus
$$
       |mn|\ge\frac{\Lambda |p|}{3(|p|+2|q|/\sqrt3)}\ge\Lambda/9 .
$$
Since the threshold in the theorem may be kept fixed, the arithmetic hypothesis is realized for sufficiently large $\Lambda$. The example is local. The end has a compact direction, and for $\Lambda>1$ this $T$ even has a rotational term at infinity. No freedom to make this change of stationary field is available in general. The result applies also to a smooth vacuum solution with those same data through the first normalized correction and a sufficiently fast given rotation on that line.

More generally, if $S_0/c$ has components $(u,v)$ in a primitive basis and its line is badly approximable, $|pu+qv|\ge c_0/(|p|+|q|)$ for all nontrivial characters. Since $K$ is independent of $S_0$, the map $(p,q)\mapsto(m/\Lambda,n)$ is invertible over the reals. Along sequences with $m\to0$ we have $|n|\ge c_1(|p|+|q|)$ eventually, with $c_1$ independent of $\Lambda$. This proves the large-speed corollary.

## 2. How the conclusions could fail to apply

There need not be a fixed arithmetic product gap. For instance take the stationary line of the same string but with $z$ period $2\pi L$ chosen so $2/(\sqrt3 L)=\sum_{k\ge1}10^{-k!}$. Truncation immediately gives $|mn|\to0$ on a sequence at any fixed speed. This does not produce a nonsymmetric vacuum metric. It excludes applying the arithmetic bound automatically. The signs (1) are insensitive to this period change.

A smooth flat profile also need not meet the exponential hypothesis. For any nontrivial character a smooth radial factor $\exp(-\rho^{-1/3})$, set to zero at $\rho\le0$, is flat, with $e^{A/\sqrt\rho}$ times it unbounded for every $A>0$. This is just a function test. In particular we do not know that a vacuum defect with these properties can exist.

## 3. Checks

[Dense.lean](Dense.lean) verifies the signed adjustment of the angular form, the linear loss estimate, the character weight correction and the exponential margins used in the iteration and absorption. [check.py](check.py) tests the differentiated weights, the compensation of the linear term, the two signs, the near-resonance example, and the small products on rational approximations to the period in §2. These are checks of algebra and examples. The projection, metric estimates and limiting arguments are paper proofs. The underlying Ricci formulas and angular perturbation also have [independent tests](../Critical/check.py).
