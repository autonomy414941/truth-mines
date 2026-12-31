# A sharp obstruction to simultaneous integral twists of norm systems

Consider the following primitivity test for an Iwasawa descent argument. At each of a list of Hecke powers we have a primitive vector in the invariant part of the finite regulator lattice. Even the global degree-two group vanishes, and each vector separately is a twist of an integral norm system. How many different powers can be obtained simultaneously? Can a sum of translates repair a failed test?

We construct a family of absolutely irreducible nonmonomial pure motives of rank four and infinite image. At layer \(5^h,\ h\ge1\), every one of the finite invariant lattices has a primitive generator \(N\) in a common determinant coordinate. The following answers are unconditional.

* **One norm system.** At \(m\) distinct Hecke powers, requiring invariant values forces a factor \(5^{h(m-1)}\) at every component. This bound can be attained everywhere by one system.
* **Sums of translates.** For \(m<5^h\), simultaneous primitive values are possible. The least number of distinct translate positions is exactly \(m\). An explicit binomial matrix tests a given set of positions. For \(m\ge5^h\), all the invariant values are divisible by five, even using every position, and this factor is sharp.
* **Two different integral constructions.** The actual inverse limit of finite top exterior biduals has index five in the top exterior bidual of Iwasawa cohomology. The generator of the larger lattice fails the integral test at every layer.

Here a norm system is defined by corestriction of top exterior classes in a specified tower. Translates in the second assertion are separate norm systems acted on by fixed group elements at the output layer. Each system itself must work across the whole list of powers. No norm relation in a second tower is assumed. In particular the negative results apply to any proposed construction that would imply these conditions.

## Arithmetic theorem

Use \(K=\mathbf Q(i)\) and its conductor-one algebraic character \((\alpha)\mapsto\alpha^4\) with cohomological 5-adic realization \(\psi\). Let \(\chi\) be cyclotomic. Take \(T_4\) to be the augmentation lattice on the five roots of \(X^5-2X^3-X^2+1\), with splitting group \(S_5\) over \(K\). Also allow \(T_1=\mathbf Z_5\). Set
\[
              D=1\quad(r=4),\qquad D=1+v_5(n)\quad(r=1).
\]
Choose positive distinct integers \(b_1,\ldots,b_m\) and a *single* Tate twist \(n\) with \(4\mid n,\ n\ge4\max_i b_i+2\). Use \(\psi=6^\ell\) to define \(K_h\) by \(\ell\bmod5^h\), with \(H_h=\operatorname{Gal}(K_h/K)\), generator \(\sigma\) corresponding to one. Write
\[
 A_h=\mathbf Z_5[H_h],\quad N=\sum_{a=0}^{5^h-1}\sigma^a,\qquad
 \mathcal B_{h,b}=\bigcap\nolimits_{A_h}^{r}
 H^1_f(K_h,T_r\otimes\psi^b\chi^n),\qquad
 \mathcal N=\varprojlim_j\mathcal B_{j,0}.
\]
The exterior bidual is the dual of the exterior power of the dual over the indicated order. The cohomology uses the inverse image of the rational finite local conditions. The allowed finite places are above \(5,13,347\). These are full integral global cohomology groups and degree two vanishes, including before passage to finite order quotients of the coefficients. The arithmetic statement and the index comparison use the *unmodified* lattice with its torsion.

In the simultaneous determinant coordinate, with \(y_i=6^{b_i}-1,\ d_i=v_5(y_i),\ E=\sum_i d_i\), we have
\[
 \begin{split}
    \mathcal N&=(5^D,Z)\ \subset\mathbf Z_5[[Z]],\\
    \mathcal B_{h,b_i}&=(5^D,(1+y_i)\sigma^{-1}-1)\ \subset A_h,\\
    \mathcal B_{h,b_i}^{H_h}&=5^{\min(d_i,(D-h)_+)}\mathbf Z_5 N .
 \end{split}
\]
For one system \(F\in\mathcal N\) the twist is \(F((1+y_i)\sigma^{-1}-1)\). The entire finite lattice at any one power is attained, since the substitution onto \(A_h\) is surjective. In the translated version one asks for \(F_a\in\mathcal N\) satisfying
\[
       \sum_{a\in U}\sigma^a F_a((1+y_i)\sigma^{-1}-1)=t_i N
                       \quad(1\le i\le m)
\]
for fixed \(U\subseteq\{0,\ldots,5^h-1\}\).

For all translates allowed, the tuple occurs if and only if the polynomial \(g\) interpolating \(t_i\) at \(y_i\) in degree \(<m\) is integral and
\[
       v_5(g(0))\ \ge\
        \min(E,(D-h)_+)+
        \sum_{j=0}^{\min(h,D)-1}
             {\bf1}\{m\ge5^{h-j-1}(4(D-j)+1)\}.                     \tag{*}
\]
For \(D\le h\) the first failure of simultaneous primitivity is exactly \(5^{h-D+1}\), and before that point a set \(U\) works if and only if the matrix \((\binom a j\bmod5)_{0\le j<m,\ a\in U}\) has row rank \(m\). For \(m<5\) the smallest uniform valuation using \(k\) positions, optimized also over their choice, is \(h\lfloor(m-1)/k\rfloor\).

The rank-one case allows the failure to be both arbitrarily late and arbitrarily large. Given \(D\le h\), take the \(b_i\) divisible by \(5^{D-1}\) so \(d_i\ge D\), and choose a sufficiently large \(n\) of valuation \(D-1\) divisible by four. Then the minimum valuation at every component rises in \(D\) single steps exactly at the thresholds in (*), attained simultaneously by a constant \(g\). In rank four choose for example \(h=1,\ n=24\) and \(b=1,2,3,4,5\). Any four of these powers can give the tuple with all \(t_i=1\) using positions \(0,1,2,3\). The fifth forces five-divisibility at all components, even after allowing the remaining position.

## Proof and review

1. [Arithmetic and transfer calculation](arithmetic.md) with a [degree-ten certificate](checks/gaussian.py).
2. [Uniform cochain presentation and norm comparison](cohomology.md), including the finite error in passage to the Iwasawa bidual.
3. [Smith theorem for displaced roots](smith.md) and [integer tests](checks/smith.py). This matrix theorem is valid over every \(\mathbf Z_p\) under its coefficient bound.
4. [Exact single and joint twist images](interpolation.md), with [arbitrary subsets, subgroup conductors and optimal short lists](positions.md). The [regular representation tests](checks/positions.py) compute the lattice directly from the evaluations.
5. [Prior art, limitations and targets](scope.md) · [Closed Lean statements](Statement.lean).

These results measure primitivity in the invariant regulator lattice of integral cohomology. No equality between an analytic leading term and any of the primitive targets is assumed or deduced.
