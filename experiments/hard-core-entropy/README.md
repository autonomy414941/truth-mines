# Hard-core entropy constants of $\mathbb Z^3$ and $\mathbb Z^4$

Let $N_d(n)$ be the number of independent sets of the grid graph $[n]^d$ and
$\kappa_d=\lim_n N_d(n)^{1/n^d}$ the hard-core entropy constant of $\mathbb Z^d$ (the
partition function per site of the hard-core lattice gas at activity 1). $\log_2\kappa_3$ is the
capacity of the three-dimensional $(0,1)$ run-length-limited constraint, also written $(1,\infty)$-RLL.

The computation below proves

$$\kappa_4 \le 1.4232804269$$

from the transfer matrix between configurations of the torus $T(2)\times T(4)\times T(6)$
(114,397,631 configurations). The best upper bound in the literature checked below was
$\kappa_4\le\kappa_3\le 1.43781634614$ (Friedland, Lundow and Markström 2010). The lower
bound $\kappa_4\ge 1.417583$ of Gamarnik and Katz (2009) is unchanged, so the interval for
$\kappa_4$ shrinks from width 0.0202 to width 0.0057. Because every layer of an independent set of
$\Lambda\times[k]$ is an independent set of $\Lambda$, $N(\Lambda\times[k])\le N(\Lambda)^k$ and
$\kappa_{d+1}\le\kappa_d$; the bound therefore holds for every $d\ge4$.

The smaller torus $T(2)\times T(4)\times T(4)$ (254,475 configurations) already gives
$\kappa_4\le 1.4249153697$.

## Standing records

Checked in the sources linked below in December 2026.

| constant | lower bound | upper bound | source |
| :--- | ---: | ---: | :--- |
| $\kappa_3$ | 1.4365871627266 | 1.43781634614 | Friedland, Lundow, Markström (2010), eq. (6.1) |
| $\kappa_3$ | 1.4364439916 | 1.4408107474 | Nagy, Zeger (2000) |
| $\kappa_3$ | 1.434493 | 1.449698 | Gamarnik, Katz (2009), Section 4.2 |
| $\kappa_4$ | 1.417583 | 1.444713 | Gamarnik, Katz (2009), Section 4.2 |
| $\kappa_4$ | | 1.43781634614 | $\kappa_4\le\kappa_3$ and the bound above |

- [Friedland, Lundow and Markström, "The 1-vertex transfer matrix and accurate estimation of
  channel capacity", IEEE Trans. Inform. Theory 56 (2010) 3692–3699](https://arxiv.org/abs/math-ph/0603001)
  (FLM) state $1.4365871627266\le e^{h_3}\le 1.43781634614$ in (6.1). The upper bound is
  $\theta_3(6,8)^{1/48}$ for the periodic $6\times8$ layer eigenvalue $37133338.84386827$ of their
  Table 4; the computation took about 21,700 CPU-hours and 3,700 GB of memory (their Table 6).
- Nagy and Zeger, "Capacity bounds for the three-dimensional (0,1) run length limited channel",
  IEEE Trans. Inform. Theory 46 (2000) 1030–1033, give $0.522501741838\le\log_2\kappa_3\le
  0.526880847825$, as quoted by [Sabato and Molkaraie (2012), eq. (18)](https://arxiv.org/abs/1101.3214).
  The upper bound is $\theta_3(4,6)^{1/24}$; the code here reproduces it (table below).
- [Gamarnik and Katz, "Sequential cavity method for computing free energy and surface pressure",
  J. Stat. Phys. 137 (2009) 205–232](https://arxiv.org/abs/0807.1551) give the $\kappa_3$ and
  $\kappa_4$ intervals above. They write that they are not aware of earlier estimates for $d=3$;
  their $\kappa_3$ interval is wider than that of Nagy and Zeger on both sides.
- [Butera and Pernici, Physica A 444 (2016) 220–234](https://arxiv.org/abs/1510.06172) restate
  the FLM interval for $\kappa_3$ and $1.417583\le\kappa_4\le\kappa_3\le1.4378$, and estimate
  $\kappa_3=1.4366(3)$ from series. [Liang (2025)](https://arxiv.org/abs/2507.04007) estimates
  $1.4365186<\kappa_3<1.4366079$ numerically, without a proof.
- Searches of arXiv and OpenAlex, the works citing FLM and Gamarnik–Katz, and
  `prior-work.md` found no later rigorous bound for $\kappa_3$ or $\kappa_4$.

## The bound

Friedland and Peled, [Theory of computation of multidimensional entropy with an application to
the monomer-dimer problem, Adv. Appl. Math. 34 (2005) 486–522](https://arxiv.org/abs/math/0402009),
Theorem 3.4: for a nearest-neighbour shift of finite type on $\mathbb Z^d$ whose constraints
$\Gamma_1,\dots,\Gamma_{d-1}$ are symmetric, and even $m_1,\dots,m_{d-1}$,

$$h \le \frac{\log\rho(\Theta_d(m'))}{m_1\cdots m_{d-1}},$$

where $\Theta_d(m')$ is the transfer digraph, with respect to $\Gamma_d$, between the
$(\Gamma_1,\dots,\Gamma_{d-1})$-covers of the torus $T(m')=T(m_1)\times\dots\times T(m_{d-1})$.
The proof uses only that the transfer matrices are symmetric, so that
$\operatorname{tr}C^{2r}\ge\rho(C)^{2r}$, and induction on $d$; $m_i=2$ is allowed.

For the hard-core model every $\Gamma_i$ is the graph on $\{0,1\}$ without the edge $1$–$1$.
With $d=4$ and $m'=(2,4,6)$, a cover of $T(2)\times T(4)\times T(6)$ is a pair
$(\sigma_1,\sigma_2)$ of disjoint independent sets of $T(4)\times T(6)$ (the two points of $T(2)$
are joined by an edge, counted twice), and two covers are joined when
$\sigma_1\cap\tau_1=\sigma_2\cap\tau_2=\emptyset$. So

$$\kappa_4\le\rho(T)^{1/48},\qquad T\big((\sigma_1,\sigma_2),(\tau_1,\tau_2)\big)=
[\sigma_1\cap\tau_1=\emptyset]\,[\sigma_2\cap\tau_2=\emptyset].$$

For a nonnegative matrix $T$ and a positive vector $v$,
$\rho(T)\le\max_s (Tv)_s/v_s$ (Collatz–Wielandt). The certificate is such a $v$ with integer entries
below $2^{34}$ and a rational $\lambda$ with $Tv\le\lambda v$ at every configuration.

## Certificates

`data/certificate-2-4-6.txt.xz` and `data/certificate-2-4-4.txt.xz`. The first line names the layer
and $\lambda=a/b$. Every other line holds $\sigma_1$, $\sigma_2$ and $v$: the two independent sets of
$T(4)\times T(m_2)$ as bitmasks, with site $(r,c)$ at bit $r\,m_2+c$, and the value of $v$. The
vector $v$ is constant on the orbits of the group generated by the translations and coordinate
reflections of $T(4)\times T(m_2)$ and the exchange of $\sigma_1$ and $\sigma_2$; each line is one
orbit.

| layer | configurations | orbits | $\lambda$ | bound on $\kappa_4$ |
| :--- | ---: | ---: | ---: | ---: |
| $T(2)\times T(4)\times T(4)$ | 254,475 | 2,824 | 83416.1748046875 | 1.4249153697 |
| $T(2)\times T(4)\times T(6)$ | 114,397,631 | 627,723 | 22800422.375 | 1.4232804269 |

## Reproduce

Check a certificate with Python 3.10 or later and numpy, from this directory:

```sh
python3 verify.py data/certificate-2-4-4.txt.xz
python3 verify.py data/certificate-2-4-6.txt.xz
```

Each prints `CERTIFIED` and the bound, or `FAILED` and the reason. The first takes seconds. The
second took 19 minutes on one core and 18 GB of memory. `verify.py` checks, in exact integer
arithmetic:

1. The layer configurations are all disjoint pairs of independent sets of $T(4)\times T(m_2)$,
   and their number equals $\operatorname{tr}M^{4}$ for the transfer matrix $M$ of
   $T(2)\times T(m_2)$, computed separately.
2. Each orbit is stored exactly once and every configuration gets the value of its orbit.
3. $(Tv)_s\le\lambda v_s$ for every configuration $s$. $Tv$ is computed in int64 through the
   factorisation of $T(4)\times T(m_2)$ into four cyclic rows of $T(m_2)$, with every partial sum
   below $2^{63}$.

It then prints the smallest 10-decimal $K$ with $K^{2\cdot4\cdot m_2}\ge\lambda$.
`test_verify.py` runs the small certificate and four tampered copies (smaller $\lambda$, one value
lowered by 1%, one orbit removed, one orbit repeated), which `verify.py` must reject.

To rebuild a certificate (this also needs scipy): `perron.py` computes the Perron vector in
floating point (`python3 perron.py 4,6 2 perron-2-4-6.npz`; 21 matrix-vector products, 22 minutes
on 16 cores and about 23 GB of memory), and `certificate.py` rounds it to
integers on orbits, computes $Tv$ exactly through float64 matrix products of 24-bit limbs (every
partial sum is an integer below $2^{53}$), and writes the certificate.

## Checks against published eigenvalues

The same transfer code, with layers $T(m_1)\times T(m_2)$, reproduces the periodic eigenvalues
$\theta_3(m_1,m_2)$ published for the three-dimensional model. The values here are from
`data/periodic-eigenvalues.txt`, rounded to 13 significant digits.

| layer | $\theta_3$ here | published |
| :--- | ---: | ---: |
| $4\times6$ | 6405.699243320 | Nagy–Zeger upper bound 0.526880847825; here $\log_2\theta_3^{1/24}=0.52688084782429$ |
| $4\times8$ | 117151.9963311 | 117151.9963311473 (FLM, Table 4) |
| $5\times5$ | 8185.111027254 | 8185.111027254276 (FLM, Table 4) |
| $5\times6$ | 51133.96879132 | 51133.96879131764 (FLM, Table 4) |
| $5\times7$ | 307078.2654460 | 307078.2654460451 (FLM, Table 4) |
| $6\times6$ | 482862.3074476 | 482862.3074476483 (FLM, Table 4) |

The table also checks itself: $T(2)\times T(2)$ is the 4-cycle, so $\theta_4(2,2,m)=\theta_3(4,m)$,
and the two are computed by different layer shapes and agree to 14 digits. The value
$\theta_4(2,4,4)=83416.17459515212$ lies just below the $\lambda$ of the $T(2)\times T(4)\times T(4)$
certificate.

## Why not $\kappa_3$

- Upper bound. The next layers after FLM's $6\times8$ are $6\times10$ and $8\times8$, with about
  $4\cdot10^{10}$ and $2\cdot10^{11}$ configurations. Even with symmetry, one vector does not fit in
  the memory of the machines used here. The bound would move only a little. The per-site values
  $\theta_3(4,n)^{1/4n}$ for $n=6,8,10$ are 1.44081, 1.44012, 1.43989, and $\theta_3(6,n)^{1/6n}$ for
  $n=6,8$ are 1.43841, 1.43782. If the $6\times n$ values fall like the $4\times n$ ones, $6\times10$
  would give about 1.4376 (a guess, not computed).
- Lower bound. FLM's 1.4365871627 lies within $2\cdot10^{-5}$ of the numerical estimates, so a better
  lower bound must be accurate to about $10^{-5}$. `lower_bounds.py` searches Friedland–Peled
  Corollary 3.5 over $1\le p,u\le12$, $0\le q,s\le6$, $1\le v\le6$, with the eigenvalues of
  `data/periodic-eigenvalues.txt`, FLM's $\theta_3(6,8)$ and the strip radii for $T(2)$ to $T(12)$.
  Its best value is 1.428329 ($p=q=u=2$, $s=3$, $v=5$).

The lower bound for $\kappa_4$ is not improved either. Its analogue of Corollary 3.5 (Theorem 3.1
in the fourth direction, then Corollary 3.5 for the three-dimensional model with alphabet the
covers of $T(p+2q)$, and Theorem 3.4 or FLM's bound for the subtracted term) nests one more
difference than in three dimensions. Over the same search, with $1\le p\le8$ and $0\le q\le3$ in
the fourth direction and every layer $T(a)\times T(b)\times T(c)$ of the table (the largest are
$T(3)\times T(4)\times T(4)$ and $T(2)\times T(3)\times T(8)$), its best value is 1.180256, far below
1.417583.

## Files

- `torus.py`: independent sets of tori, their symmetries, and the layer transfer operator.
- `perron.py`: floating-point Perron vector.
- `certificate.py`: integer certificate from the Perron vector.
- `verify.py`: exact check of a certificate.
- `test_verify.py`: the small certificate and the tampered copies.
- `eigenvalues.py`, `data/periodic-eigenvalues.txt`: floating-point eigenvalues of small layers.
- `lower_bounds.py`: the lower-bound comparison of "Why not $\kappa_3$".
- `prior-work.md`: report of `tools/check_prior_art.py`.
