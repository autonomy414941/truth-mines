# A classification in Galois towers and the Lie dimension obstruction

Use the basis and map \(G\twoheadrightarrow U\rtimes H\) of [the arithmetic input](arithmetic.md). Write \(F_\infty=F(\mu_{3^\infty})\). We allow **any** Galois extension \(\mathcal E/\mathbf Q\) inside \(\overline{\mathbf Q}\), finite or infinite. No ramification hypothesis is required. Define
\[
 \mathcal S_n(\mathcal E)=
 \bigcup_{E\subseteq\mathcal E}
 \{v\in\mathbf Q_3^2:\operatorname{res}_{E/\mathbf Q}(\textstyle\sum_i v_i z_{n,i})
                                    \in R_n(E)\},
\]
where the union runs over finite subfields and membership is tested in the rationalization. This is a lattice or a union of lattices containing \(\mathbf Z_3^2\). Its largest \(\mathbf Q_3\)-linear subspace has dimension \(r_n\), the number of directions of unbounded divisibility. For finite \(\mathcal E\) its quotient by \(\mathbf Z_3^2\) gives the saturation defect.

## Theorem 4. Exact specialization of a single module

There are closed \(\Lambda\)-submodules \(J_\epsilon\le\Lambda^2\) such that, putting \(Q_\epsilon=\Lambda^2/J_\epsilon\),
\[
\begin{split}
 \mathcal S_n(\mathcal E)
   &=\{v\in\mathbf Q_3^2: v\cdot J_{\epsilon(n)}(x_n)\subseteq\mathbf Z_3\},\\
 \big(\mathcal S_n(\mathcal E)/\mathbf Z_3^2\big)^\vee
   &\simeq Q_{\epsilon(n)}/(X-x_n)Q_{\epsilon(n)}.                     \tag{11}
\end{split}
\]
Here \(J(x)\) is the lattice image under evaluation (possibly of smaller rank), and duality is the continuous \(\mathbf Q_3/\mathbf Z_3\) dual. Every pair of closed submodules occurs. More precisely, put \(N_\mathcal E=N\cap G_\mathcal E\). The canonical pair for \(\mathcal E\) is characterized by
\[
                           \Phi(N_\mathcal E)
                  =\bigoplus_\epsilon T\otimes J_\epsilon.            \tag{12}
\]
There is a smallest Galois extension for a specified pair (12). If \(W=\bigoplus_\epsilon T\otimes Q_\epsilon\), its group is
\[
                     W\rtimes \operatorname{im}(H\to\operatorname{Aut}W).
                                                                        \tag{13}
\]
Any nonzero defect requires an \(S_5\) quotient of the Galois group. In particular restriction is saturated at every finite subfield of every prosolvable Galois extension.

**Proof.** The left side of (12) is closed and \(H\)-stable by normality. Sign and the action of \((1,4)\) give the two \(\Lambda\)-submodules as in (7). The integral span of \(S_5\) on \(T\) contains the full matrix algebra. Indeed \(1-(i\,5)\) is \(v\mapsto(v_i-v_5)(e_i-e_5)\), and multiplying these operators for distinct \(i,j\le4\) gives the analogous operator with functional \(v_j-v_5\) and output \(e_i-e_5\). The four functionals are a basis since their matrix on the differences has determinant five. Applying matrix units proves the form and uniqueness of (12).

The image of \(G_\mathcal E\) in \(W\rtimes H\) is normal and intersects the translation group trivially. If \(W\ne0\), then \(\ker(H\to\operatorname{Aut} W)=K\) is central in \(H\). Indeed some nonzero quotient of some \(Q_\epsilon\) modulo \((3,X)\) exists by Nakayama. On a residual copy of \(T/3\) a scalar action forces the permutation to be trivial by projective faithfulness. The remaining cyclotomic factor is central. Also \(W^H=0\) by the augmentation calculation. Commuting with translations and then conjugating by \(H\), as in [the finite proof](descent.md), now gives
\[
                      \operatorname{im}(G_\mathcal E)\subseteq\{0\}\rtimes K.
\]
For \(W=0\) this inclusion is automatic. Conversely the inverse image of \(\{0\}\rtimes K\) is closed normal and has exactly the required intersection with \(N\), by (7). This proves (13) and minimality. For \(W\ne0\) the image on the right of (13) surjects onto \(S_5\), proving the quotient assertion.

For \(v=3^{-s}\lambda\), \(\lambda\in\mathbf Z_3^2\), the necessity of the first equation in (11) follows by restricting to \(N_\mathcal E\), exactly as for (8). Conversely, if the evaluation condition holds then \(\sum_i\lambda_i z_{n,i}\) has cocycle values divisible by \(3^s\) on \(G_\mathcal E\) by the inclusion just proved. Its zero set modulo \(3^s\) is an open subgroup containing \(G_\mathcal E\). On the corresponding finite subfield division gives an integral class. This proves the first equality. The standard perfect pairing of \((\mathbf Q_3/\mathbf Z_3)^2\) with \(\mathbf Z_3^2\) identifies the dual of the annihilator with \(\mathbf Z_3^2/J_{\epsilon(n)}(x_n)\), yielding (11). Finite Galois subfields are cofinal in the union. This proof does not commute cohomology or removal of torsion with an infinite extension.

For another consequence, each nonzero finite translation quotient defined by simultaneous requirements in (9) has a least Galois solution given by (13) with those \(J_\epsilon\). Indeed any field meeting the requirements has \(\Phi(N_{\mathcal E})\) contained in the indicated kernel, and the same normal-image proof applies. For the trivial quotient the least field is \(\mathbf Q\).

## Theorem 5. Sharp dimension budget

Suppose \(\mathcal G=\operatorname{Gal}(\mathcal E/\mathbf Q)\) is a compact 3-adic Lie group of dimension \(d\). If any \(r_n>0\) then \(F\mathbf Q(\mu_{3^\infty})^+\subseteq\mathcal E\) and
\[
                             1+4\sum_{n\ge2}r_n\le d .                \tag{14}
\]
Every nonempty finite prescription \(r_n\in\{0,1,2\}\) of finite support is attained with equality, with no other unbounded directions. The attaining extensions may all be taken unramified outside \(3,19,151\) and infinity. No compact 3-adic Lie extension can contain the uniform minimal Galois fields of Theorem 1 at arbitrarily high levels.

**Proof.** By (12), \(W\) is a continuous quotient of the closed image of \(N\) in \(\mathcal G\). This image is \(\operatorname{Gal}(\mathcal E/\mathcal E\cap F_\infty)\). Closed subgroups and Hausdorff quotients of compact 3-adic Lie groups are again 3-adic Lie groups, with additive dimensions in exact sequences. In particular \(W\) is a finitely generated abelian pro-3 group (a uniform open subgroup has finite rank), and the \(Q_\epsilon\) are finitely generated over \(\mathbf Z_3\).

By (11), \(r_n\) is the dimension of the cokernel of \(X-x_n\) on \(Q_{\epsilon(n)}\otimes\mathbf Q_3\), equivalently the dimension of its kernel. For each parity the \(x_n\) are distinct, so summing eigenspace dimensions yields
\[
                  4\sum_n r_n\le4\sum_\epsilon
                  \operatorname{rank}_{\mathbf Z_3}Q_\epsilon=\dim W .
\]
If \(r_n>0\), the action on this nonzero rational specialized quotient of \(W\) is the permutation augmentation times \(\chi^n\). Its kernel in \(H\) lies in \(\{1\}\times\{u:u^n=1\}\), by projective faithfulness. Thus \(F\subseteq\mathcal E\) and an open cyclotomic direction is detected.

For even \(n\) the sign \(u=-1\) acts trivially. In general the field forced by this argument is \(F\mathbf Q(\mu_{3^\infty})^+\), and for an odd \(n\) it is all of \(F_\infty\). Either has Lie dimension one, so \(\dim W\le d-1\) and (14) follows.

For equality, in coordinate \(i=1,2\) of parity \(\epsilon\) take the ideal generated by
\[
              \prod_{\substack{n\ge2,\ \epsilon(n)=\epsilon\\ r_n\ge i}}
                              (X-x_n).
\]
An empty product gives the whole ring. The quotient by each nonempty product is free over \(\mathbf Z_3\) of rank its degree by division by a monic distinguished polynomial. Equivalently, one can successively evaluate at the roots and divide the remainder by \(X-x_n\). It specializes with rational rank one exactly at its specified roots. Take the smallest field (13). Its linear group has dimension one and its translations have dimension \(4\sum_n r_n\), proving equality. The original cocycles over \(L\) are unramified outside three. At any \(q\nmid3\cdot2869\), inertia acts trivially on the permutation and cyclotomic factors and on the inertia restrictions in Shapiro's formula, hence all cocycles vanish there. This gives the ramification assertion. Finally an unbounded uniform tower would force \(r_n=2\) for every \(n\), contrary to (14).

## Theorem 6. Reductive Lie towers and sharp growth at weight zero

If the \(\mathbf Q_3\)-Lie algebra of \(\mathcal G\) is reductive, then \(r_n=0\) for every \(n\ge2\). In fact there is a constant \(c_\mathcal E\) independent of \(n\) such that
\[
                  \mathcal S_n(\mathcal E)
                      \subseteq 3^{-c_\mathcal E-v_3(n)}\mathbf Z_3^2.  \tag{15}
\]
The coefficient of \(v_3(n)\) is optimal even for a virtually abelian Galois group. If the Lie algebra is semisimple, the \(v_3(n)\) term can be omitted.

**Proof.** The Lie algebra of (13) is solvable, since translations and the Lie algebra of the linear part are abelian. As a quotient of a reductive Lie algebra in characteristic zero it is abelian. Consequently an open subgroup of the linear part acts trivially on \(W\otimes\mathbf Q_3\). For instance the derivative of that action is zero, and its compact image has dimension zero, hence is finite. After making the subgroup smaller it acts trivially on \(W\). Indeed the kernel of the rational action in the automorphism group of a finitely generated \(\mathbf Z_3\)-module is finite, since the differences from the identity map into the finite torsion subgroup.

Choose \(k\ge0\) so \((1,4^{3^k})\) acts trivially on both summands. On specializing \(Q_\epsilon\) at \(x_n\), the scalar \(4^{3^k n}-1\) thus annihilates the quotient. Its valuation is \(1+k+v_3(n)\). Apply (11) to obtain (15). If the original Lie algebra is semisimple the entire solvable quotient Lie algebra is zero, so \(W\) is finite and its exponent gives a uniform bound.

To attain the slope, use (13) with \(J_0=X\Lambda^2\) and \(J_1=\Lambda^2\). The group is \(\mathbf Z_3^8\rtimes S_5\) with the two augmentation actions. At every even \(n\ge2\) the dual defect is
\[
                    (\mathbf Z/3^{\,1+v_3(n)})^2
\]
by (11). At odd \(n\) it vanishes. Thus bounding each fixed twist need not give a uniform bound over all twists. This example has no cyclotomic Lie quotient.

## Detecting the actual loss in a given Lie tower

Formula (11) reduces the problem at all weights to two finite \(\mathbf Z_3\)-module presentations with a single endomorphism \(X\). There is also a precise local description of variations in \(n\). In a fixed parity put \(x(t)=4^{t-\epsilon}-1\) for \(t\in\mathbf Z_3\). Choose finitely many generators for \(J_\epsilon\) over the Noetherian ring \(\Lambda\), and form their two-row matrix. Suppose \(Q_\epsilon\) has finite \(\mathbf Z_3\)-rank and is finitely generated over \(\mathbf Z_3\), as above. Away from a finite subset of \(\mathbf Z_3\), its two specialized Smith valuations are finite and locally constant. Near any \(t_0\) in that subset and away from \(t_0\), each is exactly
\[
                               c+b\,v_3(t-t_0)
\]
for integers \(c\) and \(b\ge0\) that can depend on the valuation and on \(t_0\).

Indeed only finitely many points can have rank loss by the eigenspace argument. The smaller valuation is the minimum of the valuations of the entries, and the sum is the minimum for the two-row minors. At a rank-loss point expand each nonzero entry or minor around \(x(t_0)\) and take out its exact order of vanishing. The remaining factor has locally constant finite valuation. Use \(v_3(x(t)-x(t_0))=1+v_3(t-t_0)\). A finite minimum of affine functions is eventually affine, and subtraction gives the larger valuation. Nonnegativity for arbitrarily close points gives nonnegative slopes. These conclusions concern the elementary divisors of the full torsion-free restriction image, independently of a choice of scalar period.

## Direct rank statement in the blueprint

The open-image statement in [the blueprint](Statement.lean) also holds for a tower that is not Galois. Vanishing on \(N\cap G_\mathcal E\) follows by divisibility at every precision, as in (8). For the open image, express the finitely many classes in the bases \(z_{n,i}\). Coboundaries vanish on \(N\). Within each weight the coefficient rows have full row rank over \(\mathbf Q_3\) by independence, and for finitely many distinct points of one parity polynomial interpolation over \(\mathbf Q_3\) gives arbitrary values. Thus the joint map out of (7) spans the entire rational target. Its compact image is a \(\mathbf Z_3\)-submodule of a finite free module and contains a power of three times that module. This proves the stated conclusion.
