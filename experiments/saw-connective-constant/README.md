# Lower bounds for the connective constant of $\mathbb Z^d$, $d=3,\dots,6$

Let $c_n$ be the number of $n$-step self-avoiding walks from the origin in $\mathbb Z^d$ and
$\mu(\mathbb Z^d)=\lim_n c_n^{1/n}$ the connective constant. The computation below proves

| $d$ | lower bound here | previous lower bound | estimate |
| ---: | ---: | ---: | ---: |
| 3 | 4.6340774 | 4.572140 | 4.684040 |
| 4 | 6.7612214 | 6.742945 | 6.7720 |
| 5 | 8.8353348 | 8.828529 | 8.8386 |
| 6 | 10.8771247 | 10.874038 | 10.8788 |

The previous lower bounds are those of
[Hara, Slade and Sokal (1993)](https://arxiv.org/abs/hep-lat/9302003), Table 1.
[Finch (1999)](https://arxiv.org/abs/math/9810155) lists the same values after the erratum of
HSS (1995), and [Kim and Pinna (2025)](https://arxiv.org/abs/2509.04568) still give the $d=3$
value, rounded to 4.57213, as the best lower bound. The search recorded in
`prior-work-high-dimensions.md` (December 2026) found no better lower bound. The estimates
are from [Clisby (2013)](https://arxiv.org/abs/1302.2106) for $d=3$ and from HSS, Table 1, for
$d\ge4$.

The proof keeps the loop erasure and restoration of Hara, Slade and Sokal (HSS) and replaces
their last step. HSS bound the weight of the loops restored at a backbone site by its maximum
over the shapes of the last $k$ backbone steps; their Section 2.5 improves this by separating
straight and bent vertices. Here Hölder's inequality and a transfer matrix over all shapes of the
last $k$ steps take the whole distribution of loop weights into account. All arithmetic is
rigorous: interval arithmetic for the lattice Green function and the loop weights, exact rational
arithmetic for the transfer-matrix certificate.

| $d$ | $k$ | states up to symmetry | weights up to symmetry | $q$ | certified lower bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 9 | 39,640 | 186,296 | 14 | 4.6340774 |
| 4 | 8 | 19,989 | 126,348 | 31 | 6.7612214 |
| 5 | 8 | 24,936 | 181,956 | 54 | 8.8353348 |
| 6 | 8 | 25,722 | 195,511 | 75 | 10.8771247 |

$k$ is the number of backbone steps a state remembers and $q$ the Hölder exponent, both
explained in "The bound". With $k=8$, the previous version of this experiment certified
$4.6307746$ for $d=3$.

For comparison, with the same weights and $k=4$ the HSS bound $(2d-1)/\max w$ is $4.560903$,
$6.739404$, $8.827424$ and $10.873631$ for $d=3,4,5,6$.

## Reproduce

Check the certificates with Python 3.10 or later, from this directory:

```sh
python3 verify.py data/weights-d3-k9.txt.xz data/certificate-d3-k9-q14.json.xz
python3 verify.py data/weights-d4-k8.txt.xz data/certificate-d4-k8-q31.json.xz
python3 verify.py data/weights-d5-k8.txt.xz data/certificate-d5-k8-q54.json.xz
python3 verify.py data/weights-d6-k8.txt.xz data/certificate-d6-k8-q75.json.xz
```

Each command prints `CERTIFIED` and the bound. Asking for one unit more in the seventh decimal
fails, for example

```sh
python3 verify.py data/weights-d4-k8.txt.xz data/certificate-d4-k8-q31.json.xz --mu 6.7612215
```

prints `REFUTED` and exits with status 1.

`verify.py` takes the loop weights as given. It rejects a weight below 1, since the empty loop
alone contributes 1, but it cannot tell whether a weight is a true upper bound. `weights.py`
certifies the weights. To rebuild the data for dimension `D` and compare it with `data/`,
install `python-flint` (Arb interval arithmetic), `numpy` and `scipy`, then run, with `R`, `K`
and `Q` from the file names in `data/`:

```sh
python3 green.py D R green-dD-rR.json
cmp green-dD-rR.json data/green-dD-rR.json
python3 weights.py data/green-dD-rR.json D K weights-dD-kK.txt
xzcat data/weights-dD-kK.txt.xz | cmp - weights-dD-kK.txt
python3 certificate.py weights-dD-kK.txt D K Q certificate-dD-kK-qQ.json
python3 verify.py weights-dD-kK.txt certificate-dD-kK-qQ.json
python3 checks.py data/green-dD-rR.json D
```

Both `cmp` commands print nothing: on Linux x86-64 with `python-flint` 0.9.0, the rebuilt Green
tables and weights match `data/` byte for byte. `green.py` takes a few minutes. `weights.py` takes about 20 minutes ($d=3$ and $d=4$) to
about two hours ($d=6$) on one core; to split it over 14 jobs, run
`python3 weights.py data/green-dD-rR.json D K part-$j.txt $j 14` for `j` from 0 to 13, then
`cat part-{0..13}.txt > weights-dD-kK.txt`.

## The bound

A *non-backtracking walk* (NBW) is a nearest-neighbour walk $\omega_0,\dots,\omega_n$ with
$\omega_{i+1}\ne\omega_{i-1}$. There are $2d(2d-1)^{n-1}$ of length $n\ge1$ from the origin, so
with $z=1/(2d-1)$

$$
\sum_{\omega\ \text{NBW from}\ 0} z^{|\omega|} = \infty. \tag{1}
$$

**Loop weights.** For a finite set $A\not\ni 0$ and a unit vector $e\notin A$, let $w(A,e)$ be
the sum of $z^{|\ell|}$ over the NBW loops $\ell$ from $0$ to $0$ (the empty loop included) that
visit no site of $A$ and whose next-to-last site is not $e$. This is
$\tilde C_2^{A,e}(0,0;z)$ in HSS. Let $K_0$ be the sum of $z^{|\ell|}$ over all NBW loops
$\ell$ at $0$. It bounds every $w(A,e)$, and it equals $\frac{2d-2}{2d-1}G(0)$ (see "Loop
weights" with $A=\emptyset$), where $G$ is the simple random walk Green function; this is finite
for $d\ge3$.

**States.** A state is an ordered $k$-tuple $s=(p_1,\dots,p_k)$ of distinct nonzero sites such
that $0,p_1,\dots,p_k$ is a self-avoiding walk. A unit vector $e\notin\{p_1,\dots,p_k\}$ moves
$s$ to $s\cdot e=(-e,\,p_1-e,\dots,p_{k-1}-e)$. For $q>1$ let $M_q$ be the matrix on states with

$$
M_q(s,t)=\sum_{e\notin s,\ s\cdot e=t} w(\{p_1,\dots,p_k\},e)^q .
$$

**Theorem.** Let $d\ge3$, $k\ge1$ and $q>1$. If $v>0$ and $\lambda>0$ satisfy $M_qv\le\lambda v$, then
$\mu(\mathbb Z^d)^{q-1}\ge (2d-1)^q/\lambda$.

*Proof.* Take an NBW $\omega$ of length $m$ from $0$. Let $\sigma_0$ be the last time $\omega$
visits $0$, let $\rho(1)=\omega(\sigma_0+1)$ and $\sigma_1$ the last time it visits $\rho(1)$, and so on
until $\sigma_n=m$. Each $\rho(j+1)$ is visited after the last visits to $\rho(0),\dots,\rho(j)$,
so $\rho$ is a self-avoiding walk. With $\sigma_{-1}=-1$, the piece $\ell_j=\omega[\sigma_{j-1}+1,\sigma_j]$ is a loop at
$\rho(j)$ that avoids $\rho(0),\dots,\rho(j-1)$. As a piece of $\omega$ it is non-backtracking,
and if $j<n$ and $\ell_j$ is not empty, its next-to-last site is not $\rho(j+1)$, because $\omega$
does not backtrack where $\ell_j$ meets the step to $\rho(j+1)$. Given $\rho$, the loops determine
$\omega$. Translating $\rho(j)$ to the origin, the loop $\ell_j$ for $k\le j<n$ is one of the loops
counted by $w(A_j,e_j)$, where $A_j=\{\rho(j-i)-\rho(j):1\le i\le k\}$ and
$e_j=\rho(j+1)-\rho(j)$; the other $k+1$ loops have weight at most $K_0$. Summing over
$\omega$ and using (1),

$$
\infty\le\sum_{n\ge0} z^n S_n,\qquad
S_n=K_0^{k+1}\sum_{|\rho|=n}\ \prod_{j=k}^{n-1}w(A_j,e_j)\quad(n>k),
$$

where $\rho$ runs over the $n$-step self-avoiding walks, and $S_n=K_0^{n+1}c_n$ for $n\le k$.
Hölder's inequality with exponents $q/(q-1)$ and $q$ gives

$$
S_n\le K_0^{k+1}\,c_n^{(q-1)/q}\Big(\sum_{|\rho|=n}\prod_{j=k}^{n-1}w(A_j,e_j)^q\Big)^{1/q}.
$$

The tuple $s_j=(\rho(j-1)-\rho(j),\dots,\rho(j-k)-\rho(j))$ is a state, $e_j\notin s_j$
because $\rho$ is self-avoiding, and $s_{j+1}=s_j\cdot e_j$. So the sum over $\rho$ is at most
$c_k\max_s(M_q^{\,n-k}\mathbf 1)(s)\le c_k\lambda^{n-k}\max v/\min v$. Hence
$S_n\le C\,c_n^{(q-1)/q}\lambda^{n/q}$ with $C$ independent of $n$. Since $c_n^{1/n}\to\mu$, the
root test shows that $\sum_n z^nS_n<\infty$ when $\mu^{(q-1)/q}\lambda^{1/q}<2d-1$. The sum
diverges, so $\mu^{(q-1)/q}\lambda^{1/q}\ge2d-1$. $\square$

With $\lambda$ the spectral radius of $M_q$, the bound tends to $(2d-1)/w^*$ as
$q\to\infty$, where $w^*\le\max w$ is the largest geometric mean of the weights around a cycle
of states, so in that limit it is at least the HSS bound $(2d-1)/\max w$. For $q$ near 1 it
gives nothing. The certificates use the best $q$ found in a coarse scan: $q$ from 12 to 16 for
$d=3$, 28 to 60 for $d=4$, 45 to 90 for $d=5$ and 60 to 120 for $d=6$.

**Symmetry.** The $2^dd!$ signed permutations of the axes act on states, and the weights and
the map $s\mapsto s\cdot e$ commute with them, so a vector that is constant on orbits and
satisfies the inequality at one state of each orbit satisfies it everywhere. The canonical
element of an orbit renumbers the axes in the order in which they first become nonzero along
$p_1,\dots,p_k$ and makes each axis positive where it first becomes nonzero; since consecutive
points differ in one coordinate, at most one axis becomes nonzero at each point. Weights are
stored for the canonical form of the sequence $(p_1,\dots,p_k,e)$. `verify.py` enumerates the
orbits from scratch, reads the upper bounds $N/2^{64}$ for the weights, and checks
$M_qv\le\lambda v$ and $\mu_{\text{lower}}^{q-1}\lambda\le(2d-1)^q$ in integer arithmetic.

## Loop weights

Let $\Gamma=\mathbb Z^d\setminus A$, with adjacency matrix $J$ and degrees $D=2d-\Delta$, where
$\Delta(v)$ counts the neighbours of $v$ in $A$. Let $N_n(y,x)$ count the NBWs of length $n$
in $\Gamma$ from $y$ to $x$. Removing the walks that backtrack at the last step gives
$N_1=J$, $N_2=N_1J-N_0D$, and $N_{n+1}=N_nJ-N_{n-1}(D-I)$ for $n\ge2$: an NBW of length
$n-1\ge1$ that ends at $x$ extends to an NBW of length $n$ along $D(x)-1$ edges. For the
generating function $N(z)=\sum_nz^nN_n$ this says

$$
N(z)\big((1+(2d-1)z^2)I-zJ-z^2\Delta\big)=(1-z^2)I .
$$

For $0<z<1/(2d-1)$ both factors are bounded operators on $\ell^2(\Gamma)$ (the rows of $N(z)$
sum to at most $1+\sum_{n\ge1}2d(2d-1)^{n-1}z^n$) and both are symmetric, so $N(z)=(1-z^2)R_A(z)$
with $R_A(z)=((1+(2d-1)z^2)I-zJ-z^2\Delta)^{-1}$. Splitting the loops at $0$ by their last
step, as in HSS (2.40), gives

$$
w(A,e)=\frac{N(0,0)-zN(0,e)}{1-z^2}=R_A(0,0)-zR_A(0,e)\quad\text{at } z=1/(2d-1) .
$$

`weights.py` computes $R_A$ from the full-lattice inverse
$((1+(2d-1)z^2)I-z\,\mathrm{Adj})^{-1}(u,v)=G_\beta(u-v)/(1+(2d-1)z^2)$, where
$\beta=z/(1+(2d-1)z^2)$ and $G_\beta$ is the simple random walk Green function at $\beta$; at
$z=1/(2d-1)$, $\beta=1/(2d)$. A Schur complement removes the sites of $A$; the Woodbury identity
then adds $-z^2\Delta$, which lives on the finitely many neighbours of $A$. For $z<1/(2d-1)$
these identities hold for bounded operators. At $z=1/(2d-1)$ we take $R_A$ to be the entrywise
limit of $R_A(z)=N(z)/(1-z^2)$. As $z$ increases to $1/(2d-1)$, the entries of $N(z)$ and
$G_\beta$ increase to their values at the endpoint (monotone convergence; they are finite
because $N(y,x)\le N_\emptyset(y,x)=\frac{2d-2}{2d-1}G(x-y)$ and $d\ge3$), and the finite
formula is continuous there because Arb certifies that the two small matrices it inverts are
invertible at the limit. So the formula with $G=G_{1/(2d)}$ gives $w(A,e)$ exactly; with interval
inputs it gives an enclosure.

## Green function

`green.py` encloses $G(x)=G_{1/(2d)}(x)$ for all $x$ with $|x_1|+\dots+|x_d|\le R$, where
$R=20$ for $d=3$ and $R=18$ for $d=4,5,6$. The weights need the differences of points of
$A\cup N\cup\{0,e\}$, where $N$ is the set of neighbours of $A$; these have
$|x_1|+\dots+|x_d|\le k+2$. The
continuous-time walk with unit jump rate is at $x$ at time $t$ with probability
$e^{-t}\prod_iI_{x_i}(t/d)$, so

$$
G(x)=\int_0^\infty e^{-t}\prod_{i=1}^dI_{x_i}(t/d)\,dt .
$$

Arb integrates rigorously over $[0,T]$, and the tail over $[T,\infty)$ is bounded as follows.
Write $s=t/d$. From $I_n(s)=\frac1\pi\int_0^\pi e^{s\cos\phi}\cos n\phi\,d\phi$,
$1-\cos n\phi\le n^2\phi^2/2$ and $1-\cos\phi\ge2\phi^2/\pi^2$ on $[0,\pi]$:

$$
e^{-s}(I_0-I_n)(s)\le\frac{n^2\pi^{5/2}}{16\sqrt2\,s^{3/2}},\qquad
0\le e^{-s}I_n(s)\le e^{-s}I_0(s)\le\frac12\sqrt{\frac{\pi}{2s}} .
$$

For $d\ge4$ the second bound puts the tail of $G(x)$ in
$\big[0,\ (\pi d/8)^{d/2}\,T^{1-d/2}/(d/2-1)\big]$. With $T=10^{20},10^{14},10^{10}$ for
$d=4,5,6$ this is at most $2.5\cdot10^{-20}$, $3.7\cdot10^{-21}$ and $6.6\cdot10^{-20}$.

For $d=3$ that tail decays too slowly. The value at the origin is Watson's integral in the
closed form of [Glasser and Zucker (1977)](https://doi.org/10.1073/pnas.74.5.1800), with the
factor $384\pi$ that is missing there restored as in
[Zucker (2011)](https://doi.org/10.1007/s10955-011-0273-0), (3.6):

$$
G(0)=\frac{\sqrt6}{32\pi^3}\,\Gamma(\tfrac1{24})\Gamma(\tfrac5{24})\Gamma(\tfrac7{24})\Gamma(\tfrac{11}{24})=1.516386059\ldots
$$

and `green.py` integrates the nonnegative integrand of
$G(0)-G(x)=\int_0^\infty e^{-t}\big[I_0(t/3)^3-I_a(t/3)I_b(t/3)I_c(t/3)\big]\,dt$ for
$x=(a,b,c)$, with $T=10^{12}$. With
$I_0^3-I_aI_bI_c\le I_0^2\big[(I_0-I_a)+(I_0-I_b)+(I_0-I_c)\big]$ the tail lies in
$\big[0,\ |x|^2\pi^{7/2}(3/T)^{3/2}/(64\sqrt2)\big]$, at most $1.3\cdot10^{-15}$ for every $x$ used.

## Checks

`checks.py` runs two checks for each dimension.

- The enclosures satisfy $G(x)=[x=0]+\frac1{2d}\sum_eG(x+e)$, a random-walk identity, at every
  site of the table whose neighbours are all in the table: 314, 431, 628 and 797 sites for $d=3,4,5,6$.
- With $k=1,\dots,4$, $(2d-1)/\max w$ agrees with all printed digits of HSS Table 2, rows
  $(\tilde2;k)$, for $d=3,4,5,6$.

## Files

- `green.py`, `weights.py`, `certificate.py`, `verify.py` and `checks.py`: the computation and
  the checks.
- `data/green-dD-rR.json`: the Green function enclosures, as exact dyadic endpoints.
- `data/weights-dD-kK.txt.xz`: upper bounds for the loop weights, one per orbit of pairs.
- `data/certificate-dD-kK-qQ.json.xz`: the certificates.
- `prior-work.md` and `prior-work-high-dimensions.md`: the searches for prior work, run before
  the computations for $d=3$ and for $d\ge4$.
