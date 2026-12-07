# A lower bound for the cubic-lattice dimer entropy from weighted slabs

**Theorem.** The close-packed dimer entropy per site of the simple cubic lattice, with natural logarithms, satisfies
$$
\boxed{\ell_3>0.44970195.}
$$
The strongest earlier public certificate we located gives $0.44786048$ from a law on $4\times4\times4$ blocks. Its trial value is below $0.44786048456281$, so the improvement exceeds $0.00184146$ per site. Combining the theorem with the published upper certificate gives $0.44970195<\ell_3\le 0.4520095976$. [Earlier block certificate](https://github.com/jh005479-sudo/open-math-agents/blob/8edcbe8c13e323f09c402e8387daa1096686537a/research-previews/physics/cubic-lattice-dimer-constant/README.md) · [Upper certificate](https://github.com/elder-plinius/V3R1T4S/pull/535)

## Reusable core & next barrier

Test the transfer matrix first across horizontal planes and then across vertical planes. Give each set of edges crossing a cut a weight obtained by counting matchings on its endpoints. Summing over the cut adds monomer and dimer weights on the exposed surfaces. One even periodic trace bounds the denominator from above. This reduces a lower bound for the three-dimensional entropy to three ordinary tube spectral radii. Their cross-sections have at most 20 vertices.

Other face weights and slab thicknesses give the same reduction. A larger even circumference in the denominator improves the approximation available from the trace at the cost of a larger cross-section. The exact entropy and a matching upper bound remain open.

## Transfer across a plane

Let $F_L$ be the periodic cubic lattice of even side $L\ge 12$. Then $\ell_3=\lim_{L\to\infty,\ L\ {\rm even}}L^{-3}\log\operatorname{PM}(F_L)$, where $\operatorname{PM}$ counts perfect matchings. This agrees with the limit on free even boxes. [Friedland and Peled, Theorem 4.1 and (4.7)](https://arxiv.org/pdf/math/0402009)

For a finite cross-section $V$, assign weights to internal monomers and dimers and a positive weight $d_i$ to each longitudinal edge at $i\in V$. Write $M(U)$ for the weighted sum of monomer–dimer tilings of the induced subgraph on $U$, with $M(\varnothing)=1$. With monomer weight zero this counts perfect matchings. Put $d_I=\prod_{i\in I}d_i$. The symmetric transfer matrix has entries
$$
K_{I,J}=\mathbf1_{I\cap J=\varnothing}\sqrt{d_I d_J}\,M(V\setminus(I\cup J)).
$$
An incoming or outgoing longitudinal bond uses its site. The remaining sites must be tiled inside the layer. Thus $\operatorname{tr}K^L$ counts the periodic tube, including each longitudinal weight once. For even $L$, a real symmetric $K$ satisfies
$$
\rho(K)^L\le\operatorname{tr}K^L\le 2^{|V|}\rho(K)^L. \tag{1}
$$
For even $k$, positive $s$, and $u^\top K^ku>0$, the spectral theorem also gives
$$
u^\top K^{k+s}u\le \rho(K)^s\,u^\top K^ku. \tag{2}
$$
Indeed, on an eigenvalue $\lambda$ this is $\lambda^k\lambda^s\le\lambda^k\rho(K)^s$.

Given a face and a subset $I$ of its sites, let $W(I)$ be the monomer–dimer sum on $I$ with chosen single-site and nearest-neighbour pair weights. Use the boundary vector $u_I=W(I)/\sqrt{d_I}$. On each of the two exposed faces in $u^\top K^k u$, $k\ge2$, the exterior square root cancels. Summing over $I$ adds the chosen single-site weight to the physical monomer weight at each face site and the pair weight to each physical in-face dimer weight. To see this, label each tile on the face as physical or auxiliary. The auxiliary tiles cover precisely $I$, reconstructing its term in $W(I)$. Physical longitudinal bonds between layers retain their full weights.

## Two slab quotients

Use the rational weights
$$
(a,b,c,e,f)=\frac1{128}(31,17,23,41,21).
$$
First cut perpendicular to $z$. Let $T$ be the unweighted perfect-matching transfer on the $L\times L$ toroidal $xy$ plane. Choose $u$ with single weight $a$ and pair weight $b$ on this plane, and put $Z_h=u^\top T^h u$. This is the partition function of a slab of height $h$, periodic in $x,y$. Its two $z$ faces have monomer weight $a$ and in-face dimer weight $1+b$. All other monomer weights are zero and all other dimer weights are one. By (1) and (2),
$$
\frac{\log\operatorname{PM}(F_L)}{L^3}\ \ge\
\frac{\log Z_4-\log Z_2}{2L^2}. \tag{3}
$$

Now read each slab in direction $y$, with symmetric transfer $U_h$ on the $L\times h$ section. Thus $Z_h=\operatorname{tr}U_h^L$. For $h=4$ take the boundary vector $v_I=W(I)/\sqrt{d_I}$ with single weight $e$ on the two $z$ boundaries and $c$ elsewhere, and pair weight $f$ throughout the $xz$ face. In this transfer $d_i=1+b$ on the $z$ boundaries and $1$ elsewhere. Set $R_j=v^\top U_4^j v$. Equations (1) and (2) imply $Z_4\ge(R_5/R_4)^L$. For the subtracted slab, (1) in the two even lengths $L$ and $10$ gives
$$
Z_2\le 2^{2L}\rho(U_2)^L\le 2^{2L}\big(\operatorname{tr}U_2^{10}\big)^{L/10}. \tag{4}
$$
All displayed partition functions are positive. For example the even periodic $x$ direction admits a perfect matching.

The three quantities $R_5,R_4,\operatorname{tr}U_2^{10}$ are periodic tubes of length $L$ along $x$. Denote their longitudinal transfer radii by $\rho_{4,5},\rho_{4,4},\rho_{2,\circ10}$, with section coordinates $(z,y)$. The first two sections are rectangles open on both axes. Starting with weight one on dimers and zero on monomers, add $a$ per incident $z$ face to a monomer and $b$ per common $z$ face to a dimer. On each $y$ face add $e$ to a monomer on a $z$ boundary, $c$ to any other monomer, and $f$ to a dimer contained in the face. Contributions from different faces add, including for longitudinal dimers at a corner. The $2\times10$ section has periodic $y$ and only the $z$ face additions.

For each fixed section, (1) gives $L^{-1}\log\operatorname{tr}K^L\to\log\rho(K)$ along even $L$. Inserting (4) and the bound for $Z_4$ in (3), the dimension factor costs only $\log(2)/L$. Consequently
$$
\ell_3\ \ge\ \tfrac12\left(\log\rho_{4,5}-\log\rho_{4,4}
                           -\tfrac1{10}\log\rho_{2,\circ10}\right). \tag{5}
$$
Every inequality precedes the thermodynamic limit. The third direction enters through the exact tube pressure.

## Integer certificate

The three certified comparisons are

| Section | Spectral comparison | Test |
| --- | ---: | --- |
| Open $4\times5$ | $\rho_{4,5}>23348.35$ | Weighted Rayleigh quotient |
| Open $4\times4$ | $\rho_{4,4}<3439.13$ | Positive vector, all coordinates |
| Cyclic $2\times10$ | $\rho_{2,\circ10}<25823.46$ | Positive vector, all coordinates |

The verifier uses the rational transfer $H_{I,J}=\mathbf1_{I\cap J=\varnothing}d_J M(V\setminus(I\cup J))$. For $D=\operatorname{diag}(d_I)$, $K=D^{1/2}HD^{-1/2}$. The lower test compares $v^\top DHv$ with $23348.35\,v^\top Dv$. For either upper test it checks $Hv<r v$ componentwise with $v>0$, so the maximum row sum after conjugation by $\operatorname{diag}(v)$ is less than $r$.

The trial vectors are generated by short integer iterations. A separate scalar recursion evaluates $128^{|V|}Hv$ exactly for each proposed vector. Scan sites in order $z+h y$ with a mask of sites reserved by earlier choices. Skip a reserved site. At a free site choose its monomer, an outgoing longitudinal edge, or an edge to a free later neighbour. The outgoing choice reserves the same site in the next layer. Multiplying every site operation by $128$, including the skip, clears all denominators. For the lower test the integer inner-product weights are $128^{|V|}d_I$.

Finally the program bounds the exponential series through term 64, with a geometric upper bound for the positive tail, to check
$$
\exp(20\cdot0.44970195)
    < (23348.35/3439.13)^{10}/25823.46 .
$$
Equation (5) proves the theorem. Run the certificate from this directory with

```sh
python3 -E -B -O verify_slab_quotients.py
```

It uses the Python standard library. Direct enumeration on both the open and the cyclic $2\times3$ section checks the transfer on a nonconstant vector. An independent weighted count on a 12-site prism checks the absorption of a face vector across the cut, including the longitudinal bond weights. Negative controls exercise the upper, lower and exponential comparisons.

## Primary-source comparisons

Friedland and Peled's Theorem 6.6 already bounds dimer entropy by differences of log transfer radii in two directions. The choice here is to insert matching partition functions on the cuts, absorb their weights on the slab surfaces and certify the resulting three small weighted radii. The December block certificate uses a matching partition function as a face weight in a block-entropy inequality. Formula (5) uses that face construction inside successive spectral quotients. [Friedland and Peled, §6](https://arxiv.org/pdf/math/0402009) · [Block certificate and its face weights](https://github.com/jh005479-sudo/open-math-agents/blob/8edcbe8c13e323f09c402e8387daa1096686537a/research-previews/physics/cubic-lattice-dimer-constant/README.md)

Lavi's Theorem 1.1 gives $\frac12\log(3125/1296)+47/10000=0.444775842629\ldots$. Subsequent public computations report $0.446083$ from short cycles and matching moments, $0.4466724497$ from cycle inequalities, and $0.44786048$ from the block law. The upper certificate at $0.4520095976$ uses the diagonal transfer in 13 sectors. The source searches are recorded in [the opening search](prior-work-opening.md) and [the final search](prior-work.md). [Lavi](https://hexagonmath.org/pdf/2611.00227v1) · [Boruszewski](https://zenodo.org/records/24760182) · [Cycle certificate](https://github.com/Balllvin/no-more-guessing/pull/23) · [Block certificate announcement](https://github.com/lefttosolve2/open-math-agents/pull/145875#issuecomment-7296771349) · [Upper certificate](https://github.com/elder-plinius/V3R1T4S/pull/535)
