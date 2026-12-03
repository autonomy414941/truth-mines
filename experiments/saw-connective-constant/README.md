# A lower bound for the connective constant of the cubic lattice

Let $c_n$ be the number of $n$-step self-avoiding walks from the origin in $\mathbb Z^3$ and
$\mu=\lim_n c_n^{1/n}$ the connective constant. The computation below proves

$$
\mu(\mathbb Z^3)\ \ge\ 4.6307746 .
$$

The best lower bound so far was $4.572140$, from
[Hara, Slade and Sokal (1993)](https://arxiv.org/abs/hep-lat/9302003), Table 2, row
$(\tilde2;4)_{\text{opt}}$. [Kim and Pinna (2025)](https://arxiv.org/abs/2509.04568) still give it
as the best lower bound.
[Clisby (2013)](https://arxiv.org/abs/1302.2106) estimates $\mu(\mathbb Z^3)\approx4.684040$.

The proof keeps the loop erasure and restoration of Hara, Slade and Sokal (HSS) and replaces
their last step. HSS bound the weight of the loops restored at a backbone site by its maximum
over the shapes of the last $k$ backbone steps; their Section 2.5 improves this by separating
straight and bent vertices. Here Hölder's inequality and a transfer matrix over all shapes of the
last $k$ steps take the whole distribution of loop weights into account. All arithmetic is
rigorous: interval arithmetic for the lattice Green function and the loop weights, exact rational
arithmetic for the transfer-matrix certificate.

| $k$ | states up to symmetry | $q$ | certified lower bound |
| ---: | ---: | ---: | ---: |
| 4 | 22 | 40 | 4.6080844 |
| 5 | 92 | 26 | 4.6166292 |
| 6 | 402 | 22 | 4.6223116 |
| 7 | 1,832 | 18 | 4.6272451 |
| 8 | 8,453 | 16 | 4.6307746 |

For comparison, the HSS bound with the same weights and $k=4$ is $4.560903$ before and
$4.572140$ after their Section 2.5 optimization.

## Reproduce

Check the certificate with Python 3.10 or later, from this directory:

```sh
python3 verify.py data/weights-k8.txt.gz data/certificate-k8-q16.json.gz
python3 verify.py data/weights-k8.txt.gz data/certificate-k8-q16.json.gz --mu 4.6307747
```

The first command prints `CERTIFIED` and the bound. The second asks for the bound
$4.6307747$, one unit in the last digit above the certified value, prints `REFUTED`, and exits
with status 1.

`verify.py` takes the loop weights as given. It rejects a weight below 1, since the empty loop
alone contributes 1, but it cannot tell whether a weight is a true upper bound. `weights.py`
certifies the weights. To rebuild the data and compare it with `data/`, install `python-flint`
(Arb interval arithmetic), `numpy` and `scipy`, then run:

```sh
python3 green.py 20 green-r20.json
cmp green-r20.json data/green-r20.json
python3 weights.py data/green-r20.json 8 weights-k8.txt
zcat data/weights-k8.txt.gz | cmp - weights-k8.txt
python3 certificate.py weights-k8.txt 8 16 certificate-k8-q16.json
python3 verify.py weights-k8.txt certificate-k8-q16.json
```

`green.py` takes about a minute and `weights.py` about half an hour on one core. To split the
weights over 14 jobs, run `python3 weights.py data/green-r20.json 8 part-$j.txt $j 14` for
`j` from 0 to 13, then `cat part-{0..13}.txt > weights-k8.txt`. Both `cmp` commands print
nothing: the rebuilt Green table and weights match `data/` byte for byte.

## The bound

A *non-backtracking walk* (NBW) is a nearest-neighbour walk $\omega_0,\dots,\omega_n$ with
$\omega_{i+1}\ne\omega_{i-1}$. There are $6\cdot 5^{n-1}$ of length $n\ge1$ from the origin, so
with $z=1/5$

$$
\sum_{\omega\ \text{NBW from}\ 0} z^{|\omega|} = \infty. \tag{1}
$$

**Loop weights.** For a finite set $A\not\ni 0$ and a unit vector $e\notin A$, let $w(A,e)$ be
the sum of $z^{|\ell|}$ over the NBW loops $\ell$ from $0$ to $0$ (the empty loop included) that
visit no site of $A$ and whose next-to-last site is not $e$. This is
$\tilde C_2^{A,e}(0,0;1/5)$ in HSS. Let $K_0$ be the sum of $z^{|\ell|}$ over all NBW loops
$\ell$ at $0$. It bounds every $w(A,e)$, and it equals $4G(0)/5\approx1.213$ (see "Loop weights"
with $A=\emptyset$), where $G$ is the simple random walk Green function.

**States.** A state is an ordered $k$-tuple $s=(p_1,\dots,p_k)$ of distinct nonzero sites such
that $0,p_1,\dots,p_k$ is a self-avoiding walk. A unit vector $e\notin\{p_1,\dots,p_k\}$ moves
$s$ to $s\cdot e=(-e,\,p_1-e,\dots,p_{k-1}-e)$. For $q>1$ let $M_q$ be the matrix on states with

$$
M_q(s,t)=\sum_{e\notin s,\ s\cdot e=t} w(\{p_1,\dots,p_k\},e)^q .
$$

**Theorem.** If $v>0$ and $\lambda>0$ satisfy $M_qv\le\lambda v$, then
$\mu(\mathbb Z^3)^{q-1}\ge 5^q/\lambda$.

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
root test shows that $\sum_n z^nS_n<\infty$ when $\mu^{(q-1)/q}\lambda^{1/q}<5$. The sum
diverges, so $\mu^{(q-1)/q}\lambda^{1/q}\ge5$. $\square$

As $q\to\infty$ the bound tends to $5/w^*$, where $w^*\le\max w$ is the largest geometric mean
of the weights around a cycle of states, so in that limit it is at least the HSS bound
$5/\max w$. For $q$ near 1 it gives nothing. The best $q$ lies in between.

The certificate lumps the states under the 48 symmetries of the lattice. The weights and the
map $s\mapsto s\cdot e$ commute with the symmetries, so a vector that is constant on orbits and
satisfies the inequality at one state of each orbit satisfies it everywhere. `verify.py`
enumerates the orbits from scratch, reads the upper bounds $N/2^{64}$ for the weights, and checks
$M_qv\le\lambda v$ and $\mu_{\text{lower}}^{q-1}\lambda\le5^q$ in integer arithmetic.

## Loop weights

Let $\Gamma=\mathbb Z^3\setminus A$, with adjacency matrix $J$ and degrees $D=6-\Delta$, where
$\Delta(v)$ counts the neighbours of $v$ in $A$. Let $N_n(y,x)$ count the NBWs of length $n$
in $\Gamma$ from $y$ to $x$. Removing the walks that backtrack at the last step gives
$N_1=J$, $N_2=N_1J-N_0D$, and $N_{n+1}=N_nJ-N_{n-1}(D-I)$ for $n\ge2$: an NBW of length
$n-1\ge1$ that ends at $x$ extends to an NBW of length $n$ along $D(x)-1$ edges. For the
generating function $N(z)=\sum_nz^nN_n$ this says

$$
N(z)\big((1+5z^2)I-zJ-z^2\Delta\big)=(1-z^2)I .
$$

For $0<z<1/5$ both factors are bounded operators on $\ell^2(\Gamma)$ (the rows of $N(z)$ sum
to at most $1+\sum_{n\ge1}6\cdot5^{n-1}z^n$) and both are symmetric, so $N(z)=(1-z^2)R_A(z)$ with
$R_A(z)=((1+5z^2)I-zJ-z^2\Delta)^{-1}$. Splitting the loops at $0$ by their last step, as in
HSS (2.40), gives

$$
w(A,e)=\frac{N(0,0)-zN(0,e)}{1-z^2}=R_A(0,0)-zR_A(0,e)\quad\text{at } z=1/5 .
$$

`weights.py` computes $R_A$ from the full-lattice inverse
$((1+5z^2)I-z\,\mathrm{Adj})^{-1}(u,v)=G_\beta(u-v)/(1+5z^2)$, where
$\beta=z/(1+5z^2)$ and $G_\beta$ is the simple random walk Green function at $\beta$; at
$z=1/5$, $\beta=1/6$. A Schur complement removes the sites of $A$; the Woodbury identity then
adds $-z^2\Delta$, which lives on the finitely many neighbours of $A$. For $z<1/5$ these
identities hold for bounded operators. At $z=1/5$ we take $R_A(1/5)$ to be the entrywise limit
of $R_A(z)=N(z)/(1-z^2)$. As $z\uparrow1/5$, the entries of $N(z)$ and $G_\beta$ increase to their
values at $1/5$ and $1/6$ (monotone convergence; they are finite because
$N(y,x)\le N_\emptyset(y,x)=\tfrac45G(x-y)$), and the finite formula is
continuous there because Arb certifies that the two small matrices it inverts are invertible at
the limit. So the formula with $G=G_{1/6}$ gives $w(A,e)$ exactly; with interval inputs it
gives an enclosure.

## Green function

`green.py` encloses $G(x)=G_{1/6}(x)$ for $x=(a,b,c)$ with $|a|+|b|+|c|\le20$. The value at
the origin is Watson's integral in the closed form of
[Glasser and Zucker (1977)](https://doi.org/10.1073/pnas.74.5.1800):

$$
G(0)=\frac{\sqrt6}{32\pi^3}\,\Gamma(\tfrac1{24})\Gamma(\tfrac5{24})\Gamma(\tfrac7{24})\Gamma(\tfrac{11}{24})=1.516386059\ldots
$$

The continuous-time walk with unit jump rate is at $x$ at time $t$ with probability
$e^{-t}I_a(t/3)I_b(t/3)I_c(t/3)$, so

$$
G(0)-G(x)=\int_0^\infty e^{-t}\big[I_0(t/3)^3-I_a(t/3)I_b(t/3)I_c(t/3)\big]\,dt ,
$$

and the integrand is nonnegative. Arb integrates it rigorously over $[0,T]$ with
$T=10^{12}$. For the tail, write $s=t/3$. From
$I_n(s)=\frac1\pi\int_0^\pi e^{s\cos\phi}\cos n\phi\,d\phi$,
$1-\cos n\phi\le n^2\phi^2/2$ and $1-\cos\phi\ge2\phi^2/\pi^2$ on $[0,\pi]$:

$$
e^{-s}(I_0-I_n)(s)\le\frac{n^2\pi^{5/2}}{16\sqrt2\,s^{3/2}},\qquad
e^{-s}I_0(s)\le\frac12\sqrt{\frac{\pi}{2s}} .
$$

With $I_0^3-I_aI_bI_c\le I_0^2\big[(I_0-I_a)+(I_0-I_b)+(I_0-I_c)\big]$ the tail lies in
$\big[0,\ |x|^2\pi^{7/2}(3/T)^{3/2}/(64\sqrt2)\big]$, at most $1.3\cdot10^{-15}$ for every $x$ used.

## Checks

- With $k=1,\dots,4$, $5/\max w$ is $4.539419527$, $4.552467545$, $4.557994057$ and
  $4.560903553$. These agree with all printed digits of HSS Table 2, rows $(\tilde2;k)$, $d=3$.
- The enclosures satisfy $G(0)-G(1,0,0)=1$, an identity of the random walk.
- `verify.py` refutes the bound one unit in the seventh decimal above the certified value.

## Files

- `green.py`, `weights.py`, `certificate.py` and `verify.py`: the computation and the check.
- `data/green-r20.json`: the Green function enclosures, as exact dyadic endpoints.
- `data/weights-k8.txt.gz`: upper bounds for the 34,959 loop weights with $k=8$, up to symmetry.
- `data/certificate-k8-q16.json.gz`: the certificate for $k=8$, $q=16$.
- `prior-work.md`: the search for prior work, run before the computation.
