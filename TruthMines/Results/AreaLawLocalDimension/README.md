# The constant in the one-dimensional area law is at least quadratic in the logarithm of the local dimension

Consider a chain of $m$ sites of dimension $d$, with an orthogonal projection $h_b$ acting on the
two sites of each bond $b$. Suppose that there is a unit vector $\Omega$ with $h_b\Omega=0$ for
all $b$, and that $\Omega$ is the only ground state of $H=\sum_bh_b$ up to scalars. The chain has
gap at least $\gamma$ *for every set of bonds* if for every set $S$ of bonds the nonzero
eigenvalues of $\sum_{b\in S}h_b$ are at least $\gamma$. The entropy at a cut is the entanglement
entropy of $\Omega$ between the two sides of the cut, with natural logarithms.

**Theorem.**

1. For every prime $q>16$ and every $n\ge1$ there is such a chain with $2n$ sites of dimension
   $d=q^{4n}$, gap at least $(1-4/\sqrt q)/3$ for every set of bonds, and entropy exactly
   $n^2\log q$ at the middle cut.
2. For $q=257$ the gap is at least $1/4$ for every set of bonds, and the entropy at the middle
   cut is $(\log d)^2/(16\log257)$.
3. For every $\delta>0$ and every $K$ there is such a chain with gap at least $1/4$ for every set
   of bonds and entropy larger than $K(\log d)^{2-\delta}$ at some cut.

| Lean declaration | Content |
| :--- | :--- |
| `ProjectionChain`, `ProjectionChain.entropy` in [Statement.lean](Statement.lean) | the chains and their entropy |
| `Claim.exists_chain` in [Statement.lean](Statement.lean) / `exists_chain` in [Solution.lean](Solution.lean) | part 1 |
| `Claim.exists_entropy_eq_sq` in [Statement.lean](Statement.lean) / `exists_entropy_eq_sq` in [Solution.lean](Solution.lean) | part 2 |
| `Claim.no_subquadratic_area_law` in [Statement.lean](Statement.lean) / `no_subquadratic_area_law` in [Solution.lean](Solution.lean) | part 3 |

The length of these chains grows with $d$: for $q=257$ there are $2n=\log d/(2\log257)$ sites. The
entropy in part 1 is a quarter of $n\log d$, the largest possible value for $n$ sites of
dimension $d$.

## Problem answered

Hastings proved that the ground states of gapped chains satisfy an area law: the entropy at a cut
is bounded independently of the length of the chain. The bound depends on the gap, the norm of the
terms and $d$. Two papers propose to reach higher dimensions through the dependence on $d$.

Aharonov, Arad, Landau and Vazirani, [*The 1D area law and the complexity of quantum states: a
combinatorial approach*](https://people.eecs.berkeley.edu/~vazirani/pubs/area.pdf) (FOCS 2011),
Section 1.4, "Open Questions":

> Of course, the most important open question is to extend the proofs to the 2D case and beyond.
> One approach is to improve the 1D area law in terms of dependence on the dimensionality of the
> particles d, to O(log d), so that when the 2D structure is viewed as 1D (for example, by fusing
> together particles along columns parallel to the cut), the 1D bound would suffice to prove a 2D
> area law. A more promising avenue would also take into account the local structure of the problem
> along the dimension of the cut.

Arad, Landau and Vazirani, [*An improved 1D area law for frustration-free
systems*](https://arxiv.org/abs/1111.2970) (Phys. Rev. B 85, 195145, 2012), prove the bound
$O(1)\cdot X^3\log^8X$ with $X=J\log(d)/\varepsilon$ for frustration-free chains with
nearest-neighbour terms of norm at most $J$, a unique ground state and gap $\varepsilon$ (their
Eq. (3)). They write in the conclusion:

> One possibility is to improve the log d dependence of the bound in Eq. (3). A bound linear in
> log d would imply an area-law in all dimensions, whereas anything like (log d)^{2−δ} would imply
> a sub-volume law for low dimensions. However, it seems to us that the right approach is to
> better understand and exploit the locality of the problem in the direction parallel to the cut.

The theorem shows that both improvements are impossible, already for $J=1$ and
$\varepsilon\ge1/4$.

## Meaning for higher dimensions

This section is an argument and is not formalized.

**The exponent 2 is the threshold.** View a square of side $h$ as a chain whose sites are its
columns. Then $\log d$ is of order $h$, so a bound of order $(\log d)^\kappa$ for chains becomes
$h^\kappa$. The volume is $h^2$. So an exponent $\kappa<2$ would give a subvolume law, and the
theorem says that there is no such exponent. A bound for chains that uses only the gap, the norm of
the terms and $d$ cannot give a subvolume law for the square.

The terms between two neighbouring columns add up to an operator whose norm grows with $h$. In the
frustration-free case this does no harm. Replace their sum by the projection onto the orthogonal
complement of their common kernel. The ground state stays the same, and by the detectability lemma
and the quantum union bound the gap decreases by at most a constant factor.

**The step from $D$ to $D+1$.** Parallel copies of the chains fill a box in $\mathbb Z^D$, with the
same gap and with entropy $(\log d)^2/(16\log257)$ per boundary edge of the half box. So the
constant in an area law in dimension $D$ is also at least quadratic in $\log d$. With columns of
height $h$ in the last direction as sites, it gives at least the order $h^2\cdot h^{D-1}$ for a
cube of side $h$ in dimension $D+1$, which is again the volume.

**What stays open.** For $D=2$ the area law is proved by other methods in the preprint [*A
two-dimensional area law from a global spectral
gap*](https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/paper.pdf)
(24 September 2026), with a Lean formalization in
[AxiomMath/AreaLaw2D](https://github.com/AxiomMath/AreaLaw2D). For $D\ge3$ it is open. The theorem
does not decide it. It shows that the area law for $D=2$, used only through its constant, does not
give a subvolume law for $D=3$.

The terms of the chains here act on all parts of a site at once. So the theorem says nothing
against arguments that use the locality of the interaction inside the columns. For $D=2$ such
arguments give the bounds $\tilde O(L^{5/3})$
([arXiv:1905.11337](https://arxiv.org/abs/1905.11337)) and $L^{1+o(1)}$
([arXiv:2103.02492](https://arxiv.org/abs/2103.02492)) at a cut of length $L$, for frustration-free
systems with a uniform lower bound for the gaps of all subsystems.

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

- shears $U\mapsto UM$, $V\mapsto VM$, $Y\mapsto M^{-1}Y$ with $M=1-s\cdot e_{t,t+1}$;
- translations of $(U_{aa},V_{aa})$ by $(x,x')$, with $xY_{ab}$ added to $I_{ab}$ for all $b$;
- translations of $Y_{n+b,b}$ by $y$, with $U_{a,n+b}\cdot y$ subtracted from $J_{ab}$ for all $a$,
  and with the scalar $\psi(-y\sum_aV_{a,n+b}E_{ab})$.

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
