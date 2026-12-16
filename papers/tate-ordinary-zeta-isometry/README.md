# Ordinary K3 surfaces with the same zeta function and no isometric isogeny

## Result

There exist ordinary K3 surfaces \(X_0,X_1\) of geometric Picard number 18 over a common finite field, with the same zeta function, whose second rational 11-adic cohomologies admit no Frobenius-equivariant similarity after any common finite extension. This holds in infinitely many characteristics. In particular there can be no algebraic correspondence inducing a cup-product isometry in the sense of [Yang](https://arxiv.org/abs/1810.08546), even geometrically. The result concerns **isometric** isogeny, not the existence of a correspondence inducing an unpolarized isomorphism, which would follow from the mixed Tate conjecture.

## Two rational periods

Let \(K=\mathbb Q(\sqrt5,i)\), \(k=\mathbb Q(\sqrt5)\), and put \(b_j(x,y)=\operatorname{Tr}_{K/\mathbb Q}(\lambda_j x\bar y)\) where \(\lambda_0=\sqrt5\), \(\lambda_1=5+4\sqrt5\), and the bar fixes \(k\) and sends \(i\) to \(-i\). Take the same embedding \(\sigma:K\hookrightarrow\mathbb C\) with \(\sigma(\sqrt5)>0\), \(\sigma(i)=i\); give the \(\sigma\)-line type \((2,0)\), its complex conjugate type \((0,2)\), and the other two lines type \((1,1)\). Both forms have the required signs: \(\lambda_j\) is positive at \(\sigma|_k\) and negative at the other place.

In the basis \(1,\sqrt5,i,i\sqrt5\), the form \(b_0\) is two copies of the hyperbolic plane (each block is \([0,20;20,0]\)); \(b_1\) is two copies of the matrix \([20,80;80,100]\), diagonalizing over \(\mathbb Q\) to \(\langle5,5,-55,-55\rangle\). Both embed rationally into \(U^3\oplus E_8(-1)^2\): for the second choose a vector of norm 5 in each of two hyperbolic planes (e.g. \(e+(5/2)f\)), and vectors of norm \(-55\) in the two negative \(E_8\) spaces, each rationally identified with \(\langle-1\rangle^8\) by the usual coordinate model and \(55=49+4+1+1\).

Mark the periods inside the integral K3 lattice through these rational embeddings. By the K3 period theorem they give complex K3 surfaces \(S_0,S_1\). Each has an integral \((1,1)\) class of positive square in the orthogonal complement of the copy of \(K\), hence is projective. No nonzero rational vector in the copy of \(K\) has zero \(\sigma\)-coordinate. Consequently the Picard number is exactly 18. Multiplication by \(K\) acts on the transcendental Hodge structure, and the Hodge endomorphism field is exactly \(K\) (Zarhin's theorem, recalled in [Taelman §2.1](https://arxiv.org/abs/1507.08547): it is a field and its degree divides the Hodge rank). The CM embedding defined by the action on \(H^{2,0}\) is the same for the two surfaces.

## Ordinary finite-field reductions

Choose one number field \(M\) containing \(K\) on which both surfaces and the adelic CM reciprocity description are defined. This uses the number-field descent for CM K3 surfaces and [Taelman, Theorem 4 and the published Proposition 25](https://msp.org/ant/2016/10-5/ant-v10-n5-p.pdf), which restate and apply Rizov's reciprocity; see also [Ito, §5](https://arxiv.org/abs/1612.05382). Exclude the finitely many rational primes below bad places of the two models and the prime 11. Take any remaining rational prime \(p\) splitting completely in \(K\), and choose a common place \(w\) of \(M\) over \(p\), above \(v\) of \(K\); write \(q=|\kappa(w)|=p^f\).

Choose \(\alpha\in K^\times\) with \(\alpha\bar\alpha=1\), valuations \(-n,+n\) at \(v,\bar v\) respectively, and zero at all other finite places. For instance take \(\alpha=\bar\pi/\pi\), with \((\pi)=v^n\) for a suitable positive \(n\). Reciprocity gives, after a common residue-field extension that also fixes the two geometric Néron–Severi groups, the same normalized Frobenius on both copies of \(K\), namely multiplication by \(\alpha^{ff'/n}\) on a common extension of residue degree \(f'\), chosen divisible by \(n\). Concretely, after extending the residue degree by a multiple of \(n\), the Frobenius idèle modulo the norm-one rational torus has the same valuations \((-[\kappa(w):\mathbb F_p],[\kappa(w):\mathbb F_p],0,0)\), scaled by the extension degree, for both surfaces. Cancel by the appropriate rational power of \(\alpha\) with integral exponent. The difference belongs to the intersection of the norm-one torus's maximal compact subgroup with its rational points, namely the finite norm-one unit group. Raising to another common power removes these units. Geometric Frobenius is the convention in Taelman's Proposition 25; changing the convention inverts both multipliers and changes no conclusion.

The four conjugates of the resulting normalized multiplier remain distinct under all positive powers: their unique negative-valuation place among the four split places above \(p\) is distinct for each conjugate, since the Galois group acts regularly on these places. In particular all four are non-torsion. Smooth proper base change respects the \(\ell\)-adic form and the specialization of the Néron–Severi subspace. The Tate theorem for divisors of K3 surfaces then gives geometric Picard rank 18: the model already supplies 18 classes, and there are only 18 root-of-unity eigenvalues. The normalized Newton slopes of the transcendental polynomial are \(-1,0,0,1\) and the other slopes are zero, proving height one. The two zeta functions are equal by smooth proper zeta factorization, since their Frobenius eigenvalues agree in every degree. Infinitely many rational primes split in \(K\).

## Local obstruction

At \(\ell=11\), the algebra \(k\otimes\mathbb Q_{11}\) is \(\mathbb Q_{11}\times\mathbb Q_{11}\): the roots of 5 modulo 11 are \(4,-4\). Both factors of \(K\) are the unramified quadratic extension \(\mathbb Q_{11}(i)\) of \(\mathbb Q_{11}\). The ratio \(r=\lambda_1/\lambda_0=4+\sqrt5\) has valuations 1 and 0 in the two \(k\)-factors, because its norm to \(\mathbb Q\) is 11 and exactly one residue is zero. Norms from an unramified quadratic extension have even valuation.

Any Frobenius-equivariant linear isomorphism of the full \(H^2(1)\)'s must carry the transcendental summands to one another, since the algebraic summands have eigenvalue 1 and the four transcendental eigenvalues are non-torsion. This remains true over every finite extension. The Frobenius multiplier in either transcendental summand generates \(K\) over \(\mathbb Q\) even after any further power. Thus the isomorphism on transcendental summands commutes with \(K\otimes\mathbb Q_{11}\) and is multiplication by some unit \(u\) of this algebra. A cup-product similarity of scalar \(s\in\mathbb Q_{11}^\times\) would require \(r u\bar u=s\) in both \(k\)-factors, by the nondegeneracy of the trace. This is impossible because the two valuations on the left have opposite parity, while the two valuations of the diagonal scalar agree. In fact \(b_0\) is split and \(b_1\) is anisotropic even over \(\mathbb Q_{11}\): an isotropic vector in \(b_1\) would equate a nonzero norm from \(\mathbb Q_{11}(i)\) with 11 times another such norm, or force both vectors zero.

Every geometric algebraic correspondence of finite type descends to some finite extension of the common field of definition and commutes with Frobenius there. The foregoing excludes an algebraic isometric isogeny. It does not exclude a non-isometric algebraic correspondence.

## Arbitrarily large equal-zeta families

More generally, for every positive integer \(m\), there is a family of \(2^m\) ordinary Picard-18 K3 surfaces over a common finite field with the same zeta function, no two of which are geometrically isogenous in the isometric sense. For each pair there is a single auxiliary prime ruling out any Frobenius-equivariant similarity over every finite extension.

Choose distinct primes \(\ell_1,\ldots,\ell_m\equiv11\bmod20\). Each splits in \(k\), and \(K/k\) is the unramified quadratic extension at both resulting places. At each \(\ell_j\), select a root \(s_j\) of 5 modulo \(\ell_j^2\) (Hensel's lemma). For each bit vector \(b\in\{0,1\}^m\), choose an integer \(a_b>\sqrt5\) by the Chinese remainder theorem so that
\[
a_b\equiv \begin{cases}
0 & b_j=0,\\
-s_j+\ell_j & b_j=1
\end{cases}\pmod{\ell_j^2}.
\]
Use \(\lambda_b=\sqrt5(a_b+\sqrt5)\) with the same period embedding as above. Both real signs are unchanged, and the rational trace form diagonalizes to
\[
\langle 5,5,-5(a_b^2-5),-5(a_b^2-5)\rangle.
\]
To embed this in the rational K3 lattice, again use two hyperbolic planes for the positive lines and the two negative \(E_8\) summands for the negative lines. Lagrange's four-square theorem supplies the required vector of positive norm \(5(a_b^2-5)\) in each rational Euclidean \(8\)-space. Therefore the same period and descent argument gives all the complex K3 surfaces simultaneously. A common number field supports the finite set of models, so infinitely many \(p\) split in \(K\), avoid the chosen auxiliary primes, and give simultaneous good reduction. A common residue-field extension fixes all the divisor classes and kills all the norm-one unit discrepancies in the preceding CM argument.

At \(\ell_j\), the pair of valuations of \(a_b+\sqrt5\) in the two branches \(+s_j,-s_j\) is \((0,0)\) when \(b_j=0\) and \((1,0)\) when \(b_j=1\). Given distinct bit vectors choose \(j\) where they differ. The ratio of the corresponding trace coefficients then has opposite valuation parity in the two branches above \(\ell_j\). The same centralizer and norm argument excludes every similarity at that \(\ell_j\), even after extending the ground field. The auxiliary prime is allowed to depend on the pair, and the common finite field may depend on \(m\).

## Scope and verification

The arithmetic matrices, valuations, and embeddings are explicit; the geometric surfaces are obtained by existence theorems, not equations. The argument relies on the period theorem, CM descent and reciprocity, smooth proper base change, and the finite-field Tate theorem for divisors on K3 surfaces. It is a written proof, not machine formalized. The isometric version of the injectivity question is stated in [Auel–Petok, Problem 3.1(1)](https://arxiv.org/abs/2505.18104) concerns isogeny in the sense of isometric étale (and possibly crystalline) realizations, as opposed to an unpolarized correspondence. Neither that weaker existence question nor the higher-codimension Tate conjecture is decided here.
