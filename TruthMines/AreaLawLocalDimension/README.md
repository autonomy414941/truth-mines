# The constant in an area law is at least quadratic in the logarithm of the local dimension

An area law bounds the entanglement entropy between a set $A$ of sites and the other sites, in the
ground state of a gapped local Hamiltonian, by $C|\partial A|$. Here $|\partial A|$ is the number
of lattice edges that leave $A$. The constant $C$ depends on the dimension $d$ of a site. This
package shows that $C$ is at least of order $(\log d)^2$, already for chains.

**Chains.** Consider a chain of $m$ sites of dimension $d$, with an orthogonal projection $h_b$
acting on the two sites of each bond $b$. Suppose that there is a unit vector $\Omega$ with
$h_b\Omega=0$ for all $b$, and that $\Omega$ is the only ground state of $H=\sum_bh_b$ up to
scalars. The chain has gap at least $\gamma$ *for every set of bonds* if for every set $S$ of bonds
the nonzero eigenvalues of $\sum_{b\in S}h_b$ are at least $\gamma$. The entropy at a cut is the
entanglement entropy of $\Omega$ between the two sides of the cut, with natural logarithms.

**Theorem.**

1. For every prime $q>16$ and every $n\ge1$ there is such a chain with $2n$ sites of dimension
   $d=q^{4n}$, gap at least $(1-4/\sqrt q)/3$ for every set of bonds, and entropy exactly
   $n^2\log q$ at the middle cut.
2. For $q=257$ the gap is at least $1/4$ for every set of bonds, and the entropy at the middle
   cut is $(\log d)^2/(16\log257)$.
3. For every $\delta>0$ and every $K$ there is such a chain with gap at least $1/4$ for every set
   of bonds and entropy larger than $K(\log d)^{2-\delta}$ at some cut.
4. Let $D\ge1$, $n\ge1$ and $d=257^{4n}$. There is a nearest-neighbour Hamiltonian on $2n$ sites
   of $\mathbb Z^D$ of dimension $d$, with terms of norm at most $1$, a unique ground state and gap
   at least $1/4$, and there is a set $A$ of sites with $|\partial A|=1$ and entropy
   $(\log d)^2/(16\log257)$.

| Lean declaration | Content |
| :--- | :--- |
| `ProjectionChain`, `ProjectionChain.entropy` in [Chain.lean](Chain.lean) | the chains and their entropy |
| `exists_chain` in [Main.lean](Main.lean) | part 1 |
| `exists_entropy_eq_sq` in [Main.lean](Main.lean) | part 2 |
| `no_subquadratic_area_law` in [Main.lean](Main.lean) | part 3 |
| `LatticeSystem`, `edgeBoundary` in [Lattice.lean](Lattice.lean) | the systems of part 4 and $\partial A$ |
| `exists_lattice_system` in [Lattice.lean](Lattice.lean) | part 4 |

Part 4 is part 2 for a chain on a coordinate axis.

## Problem answered

Arad, Landau and Vazirani, [*An improved 1D area law for frustration-free
systems*](https://arxiv.org/abs/1111.2970) (Phys. Rev. B 85, 195145, 2012), consider
frustration-free chains with nearest-neighbour terms of norm at most $J$, a unique ground state
and gap $\varepsilon$. Their bound for the entropy at a cut, Eq. (3), is $O(1)\,X^3\log^8X$ with
$X=J\log(d)/\varepsilon$. In the conclusion they turn to higher dimensions:

> One possibility is to improve the log d dependence of the bound in Eq. (3). A bound linear in
> log d would imply an area-law in all dimensions, whereas anything like (log d)^{2−δ} would imply
> a sub-volume law for low dimensions. However, it seems to us that the right approach is to
> better understand and exploit the locality of the problem in the direction parallel to the cut.

The theorem shows that both improvements are impossible. The chains have $J=1$ and
$\varepsilon\ge1/4$, and no bound $K(\log d)^{2-\delta}$ holds for all of them. In particular
there is no linear bound.

**Higher dimensions.** For $D=2$ and a gap of the full Hamiltonian, the area law is proved in the
preprint [*A two-dimensional area law from a global spectral
gap*](https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/paper.pdf)
(24 September 2026), with a Lean formalization in
[AxiomMath/AreaLaw2D](https://github.com/AxiomMath/AreaLaw2D). The constant depends on $d$ in an
unspecified way. For $D\ge3$ the area law is open. Part 4 is a lower bound for the constant in
every dimension. It does not contradict an area law, because $d$ is fixed there.

**Grouping columns** (an argument, not formalized). An area law in dimension $D$ can be applied to
a box in dimension $D+1$ by treating its columns as sites. For height $h$ and sites of dimension
$q$, the constant is then the one for local dimension $q^h$. The quotation above is about this step
from $D=1$. The notes on [three-dimensional
targets](https://github.com/AxiomMath/AreaLaw2D/blob/main/docs/3D/Targets.md) in the formalization
carry it out from $D=2$ (B.1) and say that the argument gives linear growth of the constant in $h$
"at best". By part 4 the growth is at least quadratic in $h$. In a cube of side $h=L$ the resulting
bound is at least of order $L^2\cdot L^{D-1}$, which is the volume. So a proof of a subvolume law
that goes from one dimension to the next in this way has to use the locality of the interaction
inside the columns. The bound $\tilde O(L^{5/3})$ for frustration-free systems with $D=2$ in
[arXiv:1905.11337](https://arxiv.org/abs/1905.11337) is obtained in this way.

## Closest known results

Upper bounds for the entropy of a chain at a cut:

- Arad, Kitaev, Landau and Vazirani, [arXiv:1301.1162](https://arxiv.org/abs/1301.1162):
  $\tilde O(\log^3(d)/\varepsilon)$, also for frustrated chains.
- Anshu, Arad and Gosset, [arXiv:1905.11337](https://arxiv.org/abs/1905.11337), Theorem 1.1 for a
  grid of width one: $C\gamma^{-5/6}\log^{7/3}(d/\gamma)$ for frustration-free chains of
  projections, where $\gamma$ is the least gap of a contiguous part of the chain. The chains of
  the theorem satisfy this hypothesis with $\gamma\ge1/4$. So the best exponent of $\log d$ in
  this setting lies between $2$ and $7/3$.
- The same authors, [arXiv:2103.02492](https://arxiv.org/abs/2103.02492), have better polynomial
  approximations of the ground state projection, and state the resulting entropy bound for
  constant $d$. Keeping track of $d$ in their argument seems to give the exponent $2+o(1)$. We
  have not found this stated and do not claim it.

Lower bounds:

- A linear lower bound is easy: maximally entangled pairs between neighbouring sites give
  $\tfrac12\log d$ with gap $1$. Aharonov, Harrow, Landau, Nagaj, Szegedy and Vazirani,
  [arXiv:1410.0951](https://arxiv.org/abs/1410.0951), Section 4, give a gapped chain of four
  particles with two qutrits in the middle and entropy $\Omega(\log d')$, where $d'$ is the
  dimension of the outer particles.
- Other lower bounds concern small gaps at constant $d$. The strongest one that we found, for
  frustration-free chains, is entropy of order $\gamma^{-1/2}$ (Anshu, Balasubramanian, Haferkamp,
  Harrow and Tan, [arXiv:2609.01605](https://arxiv.org/abs/2609.01605), Theorem 1.6).
- We found no earlier lower bound that is superlinear in $\log d$ at constant gap.

## Proof

**Configurations** ([Arrays.lean](Arrays.lean), [Configurations.lean](Configurations.lean),
[Sites.lean](Sites.lean)). Let $F$ be the field with $q$ elements and $\psi(x)=e^{2\pi ix/q}$.
Indices start at $0$. The basis states are tuples of matrices over $F$: $U,V$ of size $n\times2n$,
$Y$ of size $2n\times n$ and $I,J$ of size $n\times n$, where $U_{at}=V_{at}=0$ for $t<a$ and
$Y_{tb}=0$ for $t>n+b$. Site $t$ holds column $t$ of $U$ and $V$, row $t$ of $Y$, and row $t$ of
$I$ if $t<n$ or column $t-n$ of $J$ if $t\ge n$. These are at most $4n$ elements of $F$, while the
matrix $E=I-J-UY$, which compares the two halves of the chain, has $n^2$ entries.

**Moves.** Three kinds of moves act on the configurations, and all of them preserve $E$:

- shears $U\mapsto UM$, $V\mapsto VM$, $Y\mapsto M^{-1}Y$ with $M=1-s\,e_{t,t+1}$;
- translations of $(U_{aa},V_{aa})$ by $(x,x')$, with $xY_{ab}$ added to $I_{ab}$ for all $b$;
- translations of $Y_{n+b,b}$ by $y$, with $U_{a,n+b}\,y$ subtracted from $J_{ab}$ for all $a$, and
  with the scalar $\psi(-y\sum_aV_{a,n+b}E_{ab})$.

**Locality** ([Gauge.lean](Gauge.lean), [Locality.lean](Locality.lean)). The scalar depends on
$E$, hence on all sites. Conjugation by $\psi(\varphi)$ with the cubic phase
$\varphi=\sum_{a,b}\sum_tV_{at}Y_{tb}\bigl(I_{ab}-\sum_{t'\le t}U_{at'}Y_{t'b}\bigr)$ turns the
scalars of all moves into functions of the sites on which the move acts.

**Gap** ([Averages.lean](Averages.lean), [Projections.lean](Projections.lean),
[Gap.lean](Gap.lean)). The average over each group of moves is a projection $P_i$. Two groups
commute, or their commutators generate a third group that commutes with both. In the second case
$P_i$ and $P_j$ commute on the invariant vectors of the third group, and $P_iP_jP_i=q^{-1}P_i$ on
the orthogonal complement. Every $P_i$ has at most four partners of the second kind. So
$H_T=\sum_{i\in T}(1-P_i)$ satisfies $H_T^2\ge(1-4/\sqrt q)H_T$ for every set $T$.

**Unique ground state** ([Kernel.lean](Kernel.lean)). The commutators of the shears with the
translations generate the translations of all allowed entries of $U$, $V$ and $Y$. After removing
the phase, a common fixed vector is a function $G$ of the configuration that is invariant under
these translations, up to the scalars of the third kind of moves. Translating $V$ and $Y$ in
different orders gives scalars that differ if $E\ne0$, so $G=0$ there. Where $E=0$, the
translations connect every configuration to $0$, so $G$ is constant. Hence the ground state is
proportional to $\psi(-\varphi)$ on the configurations with $E=0$, and zero elsewhere.

**Entropy** ([FlatEntropy.lean](FlatEntropy.lean), [MiddleCut.lean](MiddleCut.lean)). Write
$E=A_L-A_R$ with $A_L=I-\sum_{t<n}U_{\cdot t}Y_{t\cdot}$ and
$A_R=J+\sum_{t\ge n}U_{\cdot t}Y_{t\cdot}$, which depend only on the left and on the right half.
Where $E=0$, the phase $\varphi$ is also a sum of a function of the left half and a function of
the right half. So the ground state is a product of two functions of the halves, restricted to
$A_L=A_R$. Translations of $I$ and $J$ show that all $q^{n^2}$ values of $A_L$ and of $A_R$ have
the same weight. The Schmidt spectrum is therefore flat, and the entropy is $n^2\log q$.

**One projection per bond and equal dimensions** ([Grouping.lean](Grouping.lean),
[Padding.lean](Padding.lean), [Transport.lean](Transport.lean), [Main.lean](Main.lean)). At most
three of the projections $P_i$ belong to the same bond. They are replaced by the projection onto
their common fixed vectors, which costs at most a factor $3$ in the gap. The dimension of every
site divides $q^{4n}$, and an auxiliary register at each site makes all dimensions equal to
$q^{4n}$ without changing the gap bound or the entropy.
