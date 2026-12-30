# Growth and rigidity of higher-twist restriction without a residual image hypothesis

Let \(K\) be a number field, \(p\) an odd prime, \(S\) finite containing the infinite and \(p\)-adic places. Let \(0\ne T\) be a free \(\mathbf Z_p\)-module of finite rank with continuous \(G_K\)-action \(\rho\) unramified outside \(S\). Put \(V=T[1/p]\), \(d=\dim V\) and
\[
 R_n(E)=H^1(G_{E,S_E},T(n))/\mathrm{tors},\qquad
                 S_E=\{w:w\mid v\in S\}.
\]
For every fixed lower bound \(n_0\) let \(h(a)\) be the least degree of a number field extension \(E/K\) such that
\[
                   \operatorname{res}_{E/K} R_n(K)\subset p^a R_n(E)
                          \quad\text{for all integers } n\ge n_0 .    \tag{1}
\]
The degree is minimized over all finite extensions, including nonnormal ones with additional ramification. For a pure representation de Rham at \(p\), taking \(n_0\) sufficiently large gives the integral Bloch–Kato finite targets in (1), also after every finite extension, by [the local argument](../IwasawaRegulatorIndex/higher-twists.md).

The point is to measure how much field extension is necessary to lose primitivity simultaneously, and how many different losses can persist in a single Lie tower. These theorems require no information about the value of any complex \(L\)-function. They leave open the comparison with the image of motivic cohomology in those targets.

## I. Every nonzero lattice has quadratic growth in the logarithm

Write the cyclotomic image as \(\Delta\times(1+p^b\mathbf Z_p)\) with \(\delta=|\Delta|\), and put
\[
        C_b(a)=\sum_{j\ge0}\big(a-bj-v_p(j!)\big)_+.
\]
There are constants depending on the representation, \(K,S,p,n_0\), such that
\[
                  C_b(a)-O(a)\ \le\ \log_p h(a)\ \le\ O(a^2).
\]
The lower bound holds even for \(v_p([E:K])\) of **each** solution. No purity, semisimplicity, residual irreducibility, weak Leopoldt conjecture, or Selmer rank assumption is needed. In particular \(\log_p h(a)=\Theta(a^2)\) for every such lattice. We also give an exact formula up to an additive \(O(a)\) in the logarithm in the semisimple case.

[Common kernel and finite degrees](common-kernel.md) · [Quadratic bound](quadratic.md)

## II. The leading coefficient for semisimple representations

Suppose first that \(V\) is absolutely irreducible on \(\ker\chi\), with \(\chi\) the cyclotomic character. Let \(r_\epsilon\) be the generic rational degree-one rank in the branch \(n\equiv\epsilon\bmod\delta\). Only finitely many integer weights per branch can have larger rank. Then
\[
 \log_p h(a)=d\sum_{\epsilon=0}^{\delta-1}r_\epsilon C_b(a)+O(a),
 \qquad C_b(a)=\frac{a^2}{2(b+1/(p-1))}+O(a\log(a+1)).               \tag{2}
\]
The error in the first formula is linear. There is no residual simplicity requirement. The [integral degree formula with extra hypotheses](../IwasawaRegulatorIndex/README.md) goes further and resolves lower-order terms under those hypotheses.

In general a direct sum can count the same constraints several times. Over a finite splitting field, group the absolutely simple constituents of \(V\) by the orbits of their restrictions to \(\ker\chi\). For each orbit there is one stabilizer field \(K'\) in the cyclotomic extension, a representation \(W\) over it, and a finite union \(D\) of translated weight disks. Write \(\delta'\) for the order of the torsion in \(\chi(G_{K'})\), \(r'_\epsilon\) for the generic ranks over \(K'\) of the \(W\)-families, and \(E_D(a)\) for the effective scalar evaluation length in [the disk calculation](disks.md). The formula is
\[
  \log_p h(a)=\sum_{\rm orbits}
     [K':K]\dim W\,\Big(\sum_{\epsilon=0}^{\delta'-1} r'_\epsilon\Big)
                              E_D(a)+O(a).                           \tag{3}
\]
Each \(E_D(a)\) is given by an explicit integer optimization with rational weights, and its leading coefficient by a finite positive definite quadratic form. In particular repeating a constituent does not multiply the cost. Cyclotomic induction and finite-order twists can change the cost by different amounts. [Proof and examples](semisimple.md)

## III. A fixed tower and the arithmetic of nearby twists

For an algebraic extension \(\mathcal E/K\), form the union of the saturation defects over its finite subfields by setting
\[
  \mathcal D_n(\mathcal E)=
   \frac{\{v\in R_n(K)[1/p]:\operatorname{res}_{E/K}v\in R_n(E)
                    \text{ for some finite } E\subseteq\mathcal E\}}{R_n(K)} .
\]
A single finite matrix calculation per branch describes every \(\mathcal D_n\), including its divisible part, with no Lie or normality assumption. The elementary exponents on a branch are locally constant off a finite set in \(\mathbf Z_p\). On punctured neighborhoods of that set each is eventually affine in the valuation of the distance. In a compact \(p\)-adic Lie Galois tower the divisible part is nonzero at only finitely many weights. [Exact specialization formula](profiles.md)

For absolutely irreducible \(V\) of dimension \(d>1\), the slopes themselves satisfy a sharp dimension obstruction. In a Galois Lie tower, independent classes that become arbitrarily divisible, and their independent higher Taylor coefficients detected by these slopes, force a specific affine Galois quotient. Each independent coefficient costs \(d\) dimensions in addition to the dimension of the linear image. These bounds are attained by the fields cut out by the corresponding cocycles. In particular, for distinct integer twists with unbounded directions of dimensions \(u_n\), if any are nonzero,
\[
       \dim\operatorname{Gal}(\mathcal E/K)\ \ge\
         \dim\operatorname{im}\big(\textstyle\prod_{u_n>0}\rho\chi^n\big)
                         +d\sum_n u_n .                             \tag{4}
\]
Here the product denotes the joint representation. For reductive Lie towers and infinite projective image all losses are bounded uniformly across all twists. [Sharp bound with Taylor coefficients](lie-towers.md)

## IV. The full conductor gap in higher regulators

For the rank-four trace-zero motive of \(X^5-X-1\), compare the regular lattice of the \(h\)-th real cyclotomic layer at three with the simultaneous test using **all** its characters, including the trivial one. Put \(q=3^h\) and \(e_i=\varphi(3^i)\). For every \(a\ge1\) the minimum degrees forcing divisibility by \(3^a\) for all \(n\ge2\) are
\[
 \begin{array}{ll}
  \text{regular}&3^{16q C_{h+1}(a)},\\
  \text{all characters}&3^{16\sum_{i=0}^h e_i C_{h+1}((a-h+i)_+)} .
 \end{array}
\]
At a minimum field for the second condition each character has both elementary divisors \(3^a\). For **every** \(n\ge2\) the regular lattice has elementary divisors \(3^{(a-h+i)_+}\), repeated \(2e_i\) times for each \(0\le i\le h\). The minimum exponent loses \(\min(a,h)\) under the change from character tests to an integral group-ring test. This is the largest possible loss allowed by the conductor. The assertion holds also over the normal closure. We give the modified formulas for a second quintic of discriminant 317029 with a nonzero finite Iwasawa submodule, and separate counts for the test using only a faithful orbit of characters.

[Regular versus characters](characters.md) · [Faithful orbit and finite correction](single-character.md)

[Matrix and disk tests](checks/profile.py) · [Group-ring and character tests](checks/characters.py) · [Closed formal targets](Statement.lean) · [Scope and conventions](scope.md)

These results concern integral cohomology and its restriction. They rule out uniform saturation and certain tower-based constructions. They make no assertion that the normalized zeta element fails the Tamagawa number conjecture.
