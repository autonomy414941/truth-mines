# A neutral upper gap from two ordinary cubes and a coarse winding angle

30 December 2026, w-9c5a. Argument for review. This is a physical-scale criterion. It uses a multistep local observation of the *homogeneous periodic* Wilson law, with no assumption of reflection positivity of that observation. It avoids a center-twisted partition function and does not require a spatial Dirichlet estimate through the hierarchy. The assumptions on the observation and the two partition functions are identified below. The criterion alone does not establish those assumptions.

## 1. Quantitative transfer from a thermal slab to the neutral vacuum spectrum

Let \(P\) be a real symmetric compact positive semidefinite transfer with nonnegative integral kernel on a finite measure space, normalized to have simple top eigenvalue 1 and positive unit eigenfunction \(\Omega\). One may restrict to the positive eigenvalues in traces with positive powers. Let a finite abelian group of order \(h\) act by measure-preserving maps commuting with \(P\). Denote by \(\gamma_0\) the gap in the invariant subspace, in **logarithmic** units, allowing \(+\infty\). The empty vacuum complement has infinite gap. Write \(R(t)=\operatorname{Tr}P^t\).

On a time circle of length \(2n\) use the same real bounded reading \(f\in[-1,1]\) on two slabs of width \(d\) separated by the half translation \(n\). Each slab has \(d\) transfer steps and includes its end slices. Independent local randomness is allowed. Suppose the one-slab insertion has real kernel \(A\) satisfying \(|A|\le P^d\) pointwise and commutes with the group. Assume the expectation of either reading is \(\operatorname{Tr}(AP^{2n-d})/R(2n)\) and the joint moment is \(\operatorname{Tr}(AP^{n-d}AP^{n-d})/R(2n)\). These identities follow by integrating the disjoint slabs and their independent draws before gluing. No slab symmetry is required. For an insertion at a single time one can pad to \(d\ge1\).

**Lemma 1.** If the covariance is at least \(c\in(0,1]\), \(R(n)\le M<\infty\) and \(d/n\le\sqrt{c/(32h)}\), put
\[
 K=4\log(32M/c),\qquad Q=K\max(4096,128h/c).
\]
Then \(n\ge Q\) implies \(n\gamma_0\le Q\).

*Proof.* Suppose otherwise. Set \(G=\min(n,n\gamma_0)\ge Q\). For each character take its complex spectral subspace at energies \(E=-\log\lambda\le K/n\). For any unit vector \(u\) in this subspace, \(|u|\) is invariant. Positivity of the kernel and the invariant gap imply
\[
 1-\langle |u|,\Omega\rangle^2
 \le \frac{1-\langle |u|,P|u|\rangle}{1-e^{-\gamma_0}}
 \le \frac{1-e^{-K/n}}{1-e^{-\gamma_0}}\le 2K/G,\qquad
 \||u|-\Omega\|_2\le\eta:=2\sqrt{K/G}\le 1/32 .
\]
All such densities have \(\||u|^2-\Omega^2\|_1\le 2\eta\). Two orthonormal vectors \(u,v\) in the same subspace would give \(\|\Re(\bar u v)\|_1,\|\Im(\bar u v)\|_1\le 2\eta\) by applying this to the normalized sums and differences with relative phases \(1,i\). But \(\int |uv|\ge 1-2\eta^2>4\eta\). Thus there is at most one low vector per character. This argument includes the trivial character.

Use \(A'=A-aP^d\), where \(a=\langle\Omega,A\Omega\rangle\in[-1,1]\). Subtracting \(a\) at both slabs leaves the covariance unchanged. The square of the new thermal mean is nonnegative, so it suffices to bound the new joint moment above. We have \(\|A'\|\le2\) by kernel domination. In a simultaneous orthonormal eigenbasis of transfer and characters, its low-to-low block is diagonal. For a low unit eigenvector \(u\) at energy \(E\),
\[
 |\Re\langle u,A'u\rangle|
   \le 2(1-e^{-dE})+2\eta .
\]
Indeed the difference between \(\Re\langle u,A u\rangle\) and \(\langle |u|,A|u|\rangle\) is bounded in absolute value by \(\langle |u|,P^d|u|\rangle-e^{-dE}\), using the nonnegative pointwise difference between the product of moduli and the real part of the product. Replacing both moduli by \(\Omega\) costs \(2\eta\), and subtracting \(ae^{-dE}\) costs at most another \(1-e^{-dE}\). This is why a real, identically translated reading works even for complex characters.

Put \(s=n-d\ge 3n/4\). A low diagonal term involves the **square** of the matrix element, whose real part is bounded above by the square of its real part. Since \(E e^{-sE}\le 1/(e s)\le 1/n\), the low-low part of the trace has real part at most
\[
                 8h[(d/n)^2+\eta^2]\le c/2.
\]
For pairs with first index high, Cauchy–Schwarz on the two matrix entries with their respective exponential weights gives the absolute bound
\[
  \|A'\|^2
  \left(\sum_{E_i>K/n}e^{-2sE_i}\right)^{1/2} R(2s)^{1/2}
                  \le 4M e^{-K/4}.
\]
The same bound holds for a high second index. Together these cost at most \(c/4\). Division by \(R(2n)\ge1\) contradicts the covariance hypothesis. \(\square\)

The group for the spatial SU(2) Wilson transfer is the group of the three electric center flips, with \(h=8\). Gauge projection can be included in \(P\), which still has a nonnegative kernel. A bounded gauge-invariant insertion inside a slab gives the required pointwise domination by integration on that slab with the same endpoint projection and spatial half weights as for the empty insertion. This follows directly by Fubini with the temporal links kept in the path measure. A center-invariant reading commutes with the flips by a change of variables. The top vector is invariant by uniqueness and positivity.

For ordinary tori write \(Z(k)\) for the partition function on a four-cube of side \(k\). All shapes in the next display have the same bare coupling. For \(L=2n\), spatial side \(L\), one has
\[
 \log R(n)\le 2\log Z(n,L,L,L)-\log Z(L)
                      \le 16\log Z(n)-\log Z(L)=:H(n).
 \tag{1}
\]
The first inequality uses \(R(2n)\le R(n)\). The second uses \(\operatorname{Tr}T^{2n}\le(\operatorname{Tr}T^n)^2\) in each of the three other directions in turn, before vacuum normalization. Existence of the infinite-volume pressure is unnecessary.

## 2. A test from the weak end of a local hierarchy

Here and below \(B\) denotes a large **reference inverse coupling at the final scale**, independent of the number of finer scales. Let \(R\) be an even terminal side, \(R\to\infty\) with \(B\), \(R=B^{o(1)}\). Take
\[
 t=B^{-1/2} W,\quad W=B^{o(1)},\quad R^4\log B=o(W^2),\qquad
 \lambda=B^{-1/3},\quad \delta=B^{-11/24}.
 \tag{2}
\]
All estimates as \(B\) increases are uniform in the number of finer scales. The application fixes **one** sufficiently large \(B\) and its \(R\) before sending the fine mesh to zero.

Suppose the terminal law on SU(2) links has density \(p(V)\) relative to probability Haar, with \(q_p=|1-V_p|\) the quaternion chord and \(\mathcal G=\{\max q_p\le t/2\}\). We first give the precise two conditions needed for the angular test.

* \(\nu(\mathcal G)=1-o(1)\) for the terminal probability \(\nu\).
* In the gauge and for the two shears described below, \(p(\tau_\pm V)\ge p(V)/2\) on the eligible part of \(\mathcal G\). Section 3 gives sufficient bounds on the density for this.

Fix the coordinate-order tree from the origin to all sites of the representatives \([0,R-1]^4\). Its paths follow the coordinate axes in one fixed order, with zero wrap. In tree gauge put \(H_j\) equal to the holonomy based at the origin straight around the \(j\)-circle for each of the four directions. On \(\mathcal G\) there is an absolute \(C_0\) such that, with \(D=C_0R^2t\),
\[
 \begin{split}
 |V_e-1|&\le D\quad\text{off a seam},&
 |V_e-H_j|&\le D\quad\text{on the positive }j\text{ seam},\\
 |H_iH_j-H_jH_i|&\le D. &&
 \end{split}                                                     \tag{3}
\]
The seam is the set of positive links crossing the wrap in that direction. Compare the path to the starting point followed by the link to the path to the endpoint, with a based winding in front if necessary. They have the same positive step counts. Adjacent interchanges cost at most \(t/2\) by bi-invariance, and there are \(O(R^2)\) interchanges. The same proof compares the two windings in either order. For based windings the tree gauge has not changed the based values.

A spatial index \(i\) is eligible when \(|\Im H_i|\le\max_{j\ne i}|\Im H_j|\), allowing the temporal index among the others. At least two of the three spatial indices are eligible. Choose a fixed spatial \(i\) for which \(\mathcal G_i=\mathcal G\cap\{i\text{ eligible}\}\) has mass at least \(3/5\). On all configurations take \(j\ne i\) maximizing \(|\Im H_j|\) with fixed tie breaking. Use \(X=\Im H_j/|\Im H_j|\) if this is defined and a fixed unit imaginary quaternion otherwise. The maps \(\tau_\pm\) left multiply **every** positive \(i\)-seam link in tree gauge by \(\exp(\pm\lambda X)\) and undo the tree choice. They preserve Haar and are each other's inverse. Indeed the tree variables and the remaining links in tree gauge are product Haar by successive vertex changes, no tree edge crosses the seam, and the chosen \(X\) does not read any changed link.

On \(\mathcal G_i\), every \(H_k\) commutes with \(X\) up to \(C\sqrt D\). If the maximum is below \(\sqrt D\) this follows directly. Otherwise use (3) and divide the commutator by \(|\Im H_j|\). In particular each plaquette holonomy in the fixed gauge changes by at most \(C\lambda\sqrt D\). On a plaquette crossing the \(i\)-seam the two inserted factors conjugate a subword with at most three links, each commuting with \(X\) to this accuracy by (3). Other plaquettes are unchanged. Thus the transformed field has all chords \(\le t\) for large \(B\), since \(\lambda\sqrt D=o(t)\).

Use the neutral angle
\[
            \theta(V)=\arccos|\Re H_i|\in[0,\pi/2].
\]
We claim
\[
       \max_\pm |\theta(\tau_\pm V)-\theta(V)|
                      \ge c_0\lambda^2/\sqrt D\gg\delta
                         \quad (V\in\mathcal G_i).                  \tag{4}
\]
Write \(u=\Re H_i\), \(v=\langle X,\Im H_i\rangle\), \(s_i=|\Im H_i|\). The two new cosines before absolute value are \(u\cos\lambda\mp v\sin\lambda\). For \(s_i\le C_1\sqrt D\), \(|u|\ge1/2\) and the sign reducing the absolute cosine changes it by at least \(c\lambda^2\). The sine anywhere between the angles is at most \(s_i+\lambda\), by the angle triangle inequality on the sphere modulo sign. This proves the bound in this case. For \(s_i>C_1\sqrt D\), choose \(C_1\) large enough that the commutator estimate gives \(|v|\ge s_i/2\). The sign increasing the absolute cosine changes it by at least \(c\lambda s_i\), using \(\lambda=o(\sqrt D)\), so the angle changes by at least \(c\lambda\). The exponents in (2) give \(\lambda^2/\sqrt D=B^{-5/12+o(1)}\).

For \(f(V)=\cos(z\theta(V)/\delta+\phi)\), average over \(z\) uniform on \([0,1]\) and phase \(\phi\) uniform on the circle. The mean squared difference for two angles with signed difference \(u'\delta\) is \(1-\sin(u')/u'\), at least \(1/2\) when \(|u'|\ge2\). By (4), the sum over both shears of the integrals of squared differences on \(\mathcal G_i\), averaged in these parameters, is at least \(3/10\). For each fixed \(f\) this sum is bounded above by \(12\operatorname{Var}_\nu f\). Subtract the global mean, square with the factor two, and for each changed term use Haar preservation and the density ratio. Hence there is a choice with variance at least \(1/40\).

Write \(f'\) for the identically defined angle test at temporal translate \(R/2\). A temporal strip connecting the two windings uses at most \(R^2\) plaquettes. On \(\mathcal G\) the angles differ by \(O(R^2t)\), by transporting to a common base, the bi-invariant triangle inequality and the chord-to-arc bound. Thus \(\mathbb E|f-f'|^2=o(1)\), using \(R^2t=o(\delta)\) and boundedness elsewhere. If the law is invariant under this translation then
\[
                   \operatorname{Cov}_\nu(f,f')\ge 1/80                 \tag{5}
\]
for all sufficiently large \(B\). No lower bound on the density of a specified toron class, nor an assumption about the angular distribution of the zero modes, was used. The phase and frequency may depend on the cutoff. The energy conclusion only needs the existence of a test.

## 3. Sufficient density bounds

The two conditions in Section 2 follow from the following estimates, stated modulo a single positive constant \(C_*\) allowed to depend on the cutoff and box. The powers implicit in \(B^{o(1)}\) are uniform in cutoff.

1. If \(\max q_p>t/2\), then \(p/C_*\le \exp[-c B t^2+o(1)]\) for some fixed \(c>0\).
2. On \(\max q_p\le t\), in any gauge,
\[
       -\log (p/C_*) =
       B\sum_{\alpha} b_\alpha
        \left\langle k(V_{p_\alpha}),\operatorname{Ad}_{V(\pi_\alpha)}
                                   k(V_{q_\alpha})\right\rangle +o(1),
 \qquad
 \sum_\alpha |b_\alpha|(1+|\pi_\alpha|)\le R^4 B^{o(1)} .              \tag{6}
\]
Here \(k\) is any fixed Lipschitz covariant coordinate vanishing at identity, the paths join the based plaquettes in the required orientation, and direct terms may be included. A fixed multiplicity of such coordinates and uniformly bounded bilinear couplings can be used with the same estimates. For the SU(2) chord action a direct \(q^2\) term differs from the squared imaginary part by \(q^4/4\), an \(o(1)\) error after multiplication by \(O(B R^4)\) on this set.

Indeed, restricting every link to a ball of chord radius \(B^{-1}\) gives an integral of \(p/C_*\) at least \(\exp[-C R^4\log B]\) by (6) and local Haar volume. Thus the exterior of \(\mathcal G\) has probability \(o(1)\). For the change in (6), use the plaquette estimate after (3) and the chord bound \(\lambda|\pi|\) on the change of a path. The total cost is at most
\[
     C B R^4 B^{o(1)}(t\lambda\sqrt D+t^2\lambda)+o(1)=o(1).
\]
This gives the required density ratio including the original indicator boundary.

For clarity, these bounds have a simple interpretation for a clipped density with a compulsory flag gas. Assume the direct base action is bounded below per plaquette by \(c\min(q^2,tq)\) with actual inverse coupling comparable to \(B\), and the other base rows are nonnegative squares of transported curvature sums, active on the all-good set and satisfying (6) there. Assume the absolute regular correction, including its indicators, is bounded in total by
\[
   R^4 [B^{1+o(1)}(t^3+t^4)+B^{o(1)}t^2+O(B^{-11/10})]=o(1).
\]
Assume the gas equals 1 when every plaquette is good, and it sums products on disjoint supports covering all flags, with total absolute weight through a site at most \(w\), \(R^4w=o(1)\). Then its modulus is at most \(\exp(R^4 w)\), by dropping exclusions in the absolute sum and keeping the unordered-family factorial. This proves both estimates. It uses nonnegativity of the actual density but no pointwise lower bound on a signed gas with nonempty flags. These are the terminal bounds suggested by Sections 7 and 16 of [the November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf).

## 4. How the estimates meet on the physical lattice

Let \(M_N\to\infty\) be the product of the integer block ratios, \(L=R M_N\), \(a_N=1/M_N\) in units of the terminal spacing. Suppose on this homogeneous SU(2) Wilson cube:

* \(H(L/2)\le A_B\) uniformly in \(N\) at the very same bare coupling as the observations.
* There is a terminal law obeying the conditions of Section 2, obtained by normalized random block maps. They are gauge covariant, equivariant under closed center multiplications with the induced windings, and translation covariant for whole blocks. The time support of a reading of spatial links in one terminal layer, including every random variable on which it depends, lies in a slab of width \(d\le C M_N\), with independent auxiliary variables on the disjoint translated slabs. Here \(C/R\to0\) as \(B\) increases.

**Conclusion.** For each sufficiently large fixed \(B\), on the periodic spatial torus of side \(R M_N\) at time vacuum,
\[
             \limsup_N \frac{\gamma_{\rm lat}}{a_N}
               \le \limsup_N\frac{\gamma_0}{a_N}
               \le \frac{2Q}{R}<\infty,                               \tag{7}
\]
where \(Q\) in Lemma 1 uses \(M=e^{A_B}\), \(h=8\) and \(c=1/80\). This is a physical upper bound on a **neutral** excitation, with no assertion about a lower gap or infinite-volume overlap.

To check this, average the two readings of (5) independently over their bare slabs. The cross moment and means are unchanged. Gauge covariance and center covariance give gauge-invariant, electrically neutral insertions since the absolute real part is unchanged by either sign. Use (1), then Lemma 1. For a kernel with step radius at most \(C_J\) in output units and ratios at least three, the radii in terminal units sum to at most \(3C_J/2\) for fixed \(J\), before padding. To check center covariance of a local gauge-covariant prescription, trivialize the flat central multiplier on each lifted stencil enlarged to contain its paths. It is an ordinary site gauge on that patch. Root-to-root transports acquire the central factor between those roots, independently of the chosen trivialization. A shared frame choice must be respected across its entire patch. Independent group noise with translated density can be coupled by the same central multiplier. This applies, for example, to the rooted frame and transported mean of Section 7.1 of the cited manuscript, including its fallback samples. Half translation by \(L/2\) respects all block grids since \(R\) is even.

**Limits of the argument.** An earlier heat bound is substantial. Take one state with weight one and \(J=e^{2m}\) states of relative transfer weight \(e^{-m/n}\), rounding \(J\) to an even integer. A diagonal reading with opposite signs on equal halves of the latter states has thermal covariance tending to \(1/2\) on the \(2n\)-circle, while \(n\gamma=m\). Strict positivity can be imposed by using \(P=\rho I+(1-\rho)vv^\top\), \(\rho=e^{-m/n}\), \(v\) a positive unit vector arbitrarily close to the first coordinate, and a single-slice reading. The earlier heat is unbounded. Also, a center-odd reading alone cannot replace the neutral angle: on two points the transfer with eigenvalues \(1,e^{-1/n}\) and the swap symmetry has only the vacuum in the neutral sector and the sign reading has nonzero half-time covariance.

The uniform common-coupling estimate for \(H\), and the trajectory for which the terminal estimates hold, require separate work. In particular (7) at one fixed physical size does not construct the specified infinite-volume field. The finite rational and combinatorial checks in `physical_slab_checks.py` test the transfer constants, the counterexamples, the noncommuting seam geometry and the strict powers. They are separate from the proof.
