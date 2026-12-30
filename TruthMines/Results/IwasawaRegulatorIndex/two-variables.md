# Two independent weights for a family of pure motives

We prove [Theorem B](README.md), including a sharp obstruction for a fixed-rank family with infinite Galois images. The variables are the Tate twist and an algebraic Hecke-character power. Neither is a formal auxiliary test point.

## The motives and the arithmetic image

Let \(K=\mathbf Q(s)\) with \(s^2=-2\), \(L=\mathbf Q(\theta)\) with \(\theta^5=\theta+1\), \(B=KL\), and \(F\) the normal closure of \(L\). The group of \(F/\mathbf Q\) is \(S_5\), with quadratic subfield \(\mathbf Q(\sqrt{2869})\), as in [the first quintic calculation](../QuinticRegulatorDescent/arithmetic.md). In particular \(K\) is linearly disjoint from \(F\). Let \(T\) be the rank-four augmentation lattice on the embeddings of \(B/K\) over \(\mathbf Z_3\).

The norm \(a^2+2b^2\) on \(\mathbf Z[s]\) is Euclidean by rounding both coordinates, and the units are \(\{\pm1\}\). Hence \((\alpha)\mapsto\alpha^2\) defines an algebraic Hecke character of conductor one. Choose a 3-adic embedding of \(K\) and write \(\psi\) for its cohomological 3-adic realization. For arithmetic Frobenius at \(\mathfrak l=(\alpha)\nmid3\) the eigenvalue is \(\alpha^{-2}\) in this convention. It is unramified outside three. These characters are motivic by the standard CM construction. In this example one may take the square of a CM eigenline of an elliptic curve with endomorphisms \(\mathbf Z[\sqrt{-2}]\) over \(K\), for instance \(y^2=x^3-4x^2+2x\) of \(j=8000\). The degree-two quotient at \((0,0)\) is its \(-2\) twist. At good split primes the CM eigenvalue on the Tate module generates the prime or its conjugate according to the chosen embedding. The unit ambiguity disappears on squaring. Choosing the corresponding cohomological line gives the stated character by the CM theorem (or agreement at the density-one set of degree-one good primes).

The motives with lattices \(T\otimes\psi^m\), \(m\ge1\), have weight \(2m\) and are absolutely irreducible. They are nonmonomial, since untwisting an induction from a character would induce the finite augmentation representation from a character. Its action on the four cosets would factor through \(S_5\), which has no transitive action of degree four. Their images are infinite.

Since three splits in \(K\), the local units above three have two \(\mathbf Z_3^\times\) coordinates \(u,v\). With arithmetic reciprocity the pair \((\chi,\psi)\) there is
\[
                       ((uv)^{-1},u^2)
\]
after ordering the embeddings. Indeed the cyclotomic component is inverse norm and the 3-adic factor for the inverse-square ideal character is the square at the selected place. This maps onto \(\mathbf Z_3^\times\times(1+3\mathbf Z_3)\). In particular \(\psi\bmod3=1\), also clear on Frobenius. The joint extension is abelian and unramified outside three. The only nontrivial abelian subextension of \(KF/K\) ramifies above 19 and 151. Thus the full image with permutations is
\[
                  H=S_5\times\mathbf Z_3^\times\times(1+3\mathbf Z_3).
\]
Put \(N=\ker(G_K\to H)\).

For \(n\ge2m+2\), the integral Bloch–Kato lattice at \(K\) for \(T\otimes\psi^m(n)\) is the full degree-one lattice. At three all Hodge–Tate weights are at most \(-2\) with \(\chi\) of weight \(-1\). Away from three Frobenius eigenvalues on the local dual with twist one have absolute value \((Nv)^{m+1-n}\), up to the finite permutation action. Thus the local dual invariants vanish, also after finite base changes. The local dimension formulas are detailed in [the higher-twist argument](higher-twists.md). By Shapiro this degree-one lattice is the trace-zero part of the scalar cohomology over \(B\) with coefficients \(\psi^m\chi^n\). The scalar classes are unramified outside three by the tame inertia calculation, since the scalar action there is unramified and its twist by \(-1\) has no Frobenius invariants. The same arguments work at every finite base change, using the factors of the étale algebra as in the first quintic.

## A degree-ten certificate

The power bases for \(K,L\) have coprime discriminants, so the products \(\theta^i s^j\), \(0\le i<5,\ 0\le j<2\), give an integral basis of \(B\) with discriminant \(-2869^2\cdot8^5\). Its signature is \((0,5)\). The Minkowski bound is
\[
          (4/\pi)^5\,\frac{10!}{10^{10}}\,2869\cdot 8^{5/2}<640 .
\]
The [class and unit certificate](checks/compositum.py) supplies generators for all prime ideals within this bound. For degree one, it enumerates all pairs of roots of the two defining polynomials over each prime field up to 640. There are 58 pairs of ideals interchanged by \(s\mapsto-s\). For a representative of each, the table gives an element vanishing at that pair of roots and of absolute norm \(q\), so it generates the indicated prime.

For higher degrees only primes \(q\le25\) can occur. The complete list of degrees within the bound is
\[
                   2:(2,3),\quad 3:(5,5),\quad
                   7:(2,2),\quad 23:(2).
\]
To check this, modulo two the quintic has degrees two and three, and the other polynomial has a double root. At three and five the quintic is irreducible and the quadratic splits only at three. At seven the quintic has degrees two and three, while the quadratic is irreducible. For larger primes in this range only residue degree two matters. Count linear and irreducible quadratic factors of the quintic, using each distinct factor once. An irreducible quadratic gives two degree-two primes in the product, and a linear factor gives one if the other polynomial is irreducible. This follows by tensoring finite residue fields. In all four cases on the list there is no degree-one prime. The norms of the listed generators force their ideals to be prime, and a full rank test for the sum of the two ideals modulo \(q\) verifies distinctness where needed. Thus \(B\) has class number one.

There are two places of \(B\) above three, both unramified of degree five. In the product basis, each of
\[
\begin{array}{rrrrr|rrrrr}
 -1&0&0&0&1&0&0&0&0&0\\
 1&1&0&0&-1&0&0&0&0&0\\
 -2&-1&0&-1&2&0&-1&1&0&0\\
 1&-2&-1&2&0&-1&-1&2&0&0
\end{array}
\]
has absolute norm one. Their images under \((u^{242}-1)/3\bmod3\) in \(\mathcal O_B/3\) have rank four, as checked by exact multiplication and reduction. Thus the four-dimensional global unit lattice maps primitively at three, by the local logarithm.

## Lifting the trace-zero part in two variables

Write \(G_{D,3}\) for ramification restricted to three and infinity in \(D=K,B\). For \(\epsilon=0,1\), the dimensions of \(H^1(G_{D,3},\mathbf F_3(\epsilon))\) and \(H^2\) are
\[
\begin{array}{c|cc|cc}
 & h^1_0 & h^2_0 & h^1_1 & h^2_1\\ \hline
 K&2&0&2&1\\
 B&6&0&6&1
\end{array}
\]
Indeed the even degree-one dimensions come from class number one and the local units modulo the global units, of dimensions \(2-0\) and \(10-4\). For odd degree one use Kummer theory and the 3-unit ranks \(0+2\) and \(4+2\). Neither field contains \(\mu_3\). The global Euler characteristic gives degree two. For odd parity the maps in degree two to absolute cohomology are injective. By the Kummer sequence the classes are the order-three local Brauer invariants at the two 3-adic places with sum zero, since the 3-class groups vanish. The trace from \(B\) to \(K\) on this line is injective. Indeed restriction followed by trace is multiplication by five and restriction respects the two allowed places. In local invariants restriction multiplies each entry by five.

Take \(\Lambda_2=\mathbf Z_3[[X,Y]]\), \(\mathfrak n=(3,X,Y)\), with scalar action
\[
   \chi(g)^\epsilon(1+X)^{\ell(\chi(g))}
                    (1+Y)^{\ell(\psi(g))},\qquad \ell(u)=\log\langle u\rangle/\log4 .
\]
Over \(B\) start with a basis of the four-dimensional kernel of trace in degree one for the residual coefficient. These classes lift to compatible trace-zero cocycles modulo \(\mathfrak n^j\). Here and below the trace-zero condition before projection means trace zero in cohomology. In fact the obstruction to each successive lift lies in a direct sum of residual degree-two groups. For even parity these vanish. For odd parity inflate the obstruction to absolute cohomology and apply corestriction to \(K\). It maps to zero since corestriction commutes with the connecting map and the given class has trace zero. Injectivity on the residual degree-two line proves that the original obstruction vanishes. After lifting, subtract one fifth of the pullback of the new trace. This preserves the old class. Corestriction preserves the condition unramified outside three, by the restriction-corestriction double coset formula on inertia, since the scalar coefficient is unramified there. Representatives can be made compatible by lifting the adjusting degree-zero cochains.

Inflate the resulting cocycles to the absolute group, apply Shapiro to the permutation module over \(K\), and project to the augmentation. At each \(x_n=4^{n-\epsilon}-1,\ y_m=4^m-1\) in the indicated range their classes form a basis of the integral \(H^1\) at \(K\). To see this, the trace-zero scalar cohomology modulo three has dimension four. The higher-twist trace-zero integral classes reduce there with kernel three times the integral classes, by the long exact sequence and the splitting by five. The four reductions are independent and lift. The integral classes are torsion-free by the absence of residual augmentation invariants. This proves the basis assertion.

## Joint degree

On \(N\) these eight cocycles jointly have image
\[
                 \bigoplus_{\epsilon=0,1}(T\otimes\Lambda_2)^4 .
\]
The argument of [(5)](degree.md) applies. The matrix span from \(S_5\) is full, the two sign projectors split the branches, and the actions of 4 in the two scalar factors supply \(X\) and \(Y\). Residual restriction is injective by Shapiro to \(S_4\) and vanishing of augmentation invariants for \(S_5\), even with both scalar factors. Nakayama proves the equality. Thus the degree proof applies unchanged to evaluation at all the pairs \((x_n,y_m)\).

In either parity these pairs are dense in \((3\mathbf Z_3)^2\). First choose \(m\) in any prescribed residue class modulo a high power of three, then take \(n\) of the prescribed parity and 3-adic precision arbitrarily large. The lower inequality on \(n\) removes no open set. The evaluation image of \(\Lambda_2\) on this disk modulo \(3^a\) has length
\[
        \sum_{i,j\ge0}(a-d_i-d_j)_+,\qquad d_i=i+v_3(i!).
\]
Indeed take products \(P_i(X)P_j(Y)\) of the Newton polynomials in [the one-variable proof](asymptotic.md). Truncate either variable at degree \(a\). The normalized binomial evaluation matrix on the grid is a tensor product of two triangular matrices with unit diagonals. The individual scale factors have valuations \(d_i+d_j\). There are two branches, four basis classes and four lattice coordinates, proving the exponent \(32\sum_{i,j}(a-d_i-d_j)_+\). The first exponents are \(32,128,320\) for \(a=1,2,3\). The sum is \(2a^3/27+O(a^2\log(a+1))\) by summing with \(d_i=3i/2+O(\log(i+1))\).

The minimum divides every admissible degree, and a field attaining it is disjoint from the joint linear extension. As in the proof of (6), the kernel of the simultaneous reduction at precision \(a\) still evaluates onto \(3^a\mathbf Z_3\) at each pair, using the constant \(3^a\). Thus at the minimum field and its normal closure all four elementary divisors are exactly \(3^a\) at every tested pair.
