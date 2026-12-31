# Explicit quadratic descent at the dyadic prime

In the [quintic notation](README.md) set \(E=F(i)\). The original class \(\beta\) is a sum of 49 symbols in \(E\). The following calculation produces a sum \(X\) of 1,490 signed terms over \(F\) with
\[
                    D(X)=2D(\beta),\qquad
                    \delta X=0\quad\text{rationally}.              \tag{10}
\]
It is used to determine the **integral** index at two. The initial factor of two is retained throughout the calculation. The construction is a quadratic norm calculation using the rational-function reciprocity method. See also Bolbachan, [The norm map on the Bloch group for quadratic extensions](https://arxiv.org/abs/2010.06575) and [Chow dilogarithm and strong Suslin reciprocity law](https://arxiv.org/abs/2108.11862). We include the specific identities and the proof of the signs to make the integer certificate independent of conventions on norm maps.

## A three-variable formula

For a field of characteristic zero in this calculation, use symbols \([z]\), with \([0]=[1]=[\infty]=0\). In this section we need their two evaluations \(D(z)\) and \(\delta[z]=z\wedge(1-z)\) in the rationalized exterior square. All symbol identities in the construction mean equality under both evaluations. They can be applied after embedding the coefficient field in \(\mathbf C\). The three-symbol argument below uses only rational functions split over the indicated field.

Use \(U\) for a variable. Define an alternating trilinear rule, multiplicative in its inputs, by zero when one input is constant and
\[
  \mathcal H\big((U-a)\wedge(U-b)\wedge(U-c)\big)
        =\left[\frac{c-a}{b-a}\right].
\]
For repeated roots take zero. This makes sense since a split rational function modulo constants has the linear factors as a free basis. Both evaluations are alternating by the six symmetries. We use the following identity when \(f,1-f\) split and \(f(\infty)=\infty\).
\[
        \mathcal H(f\wedge(1-f)\wedge(U-c))=[f(c)].                 \tag{11}
\]

Here is a direct verification. For any triple of split functions, applying \(\delta\mathcal H\) is the sum of the exterior residues of the triple, including infinity. At a point with parameter \(z\) the residue sends \(z\wedge u\wedge v\) to \(\bar u\wedge\bar v\) for units and kills triples of units. To check the formula by multilinearity take three distinct monic linear factors. The infinity residue vanishes and the finite sum is
\[
   (a-b)\wedge(a-c)-(b-a)\wedge(b-c)+(c-a)\wedge(c-b),
\]
which is the stated boundary by expansion, since signs disappear rationally. For one constant and two linear factors the two finite terms cancel, and with two constants the infinity term cancels the finite term. This proves the formula. In \(f\wedge(1-f)\wedge(U-c)\) only \(c\) can contribute. At a zero or pole of \(f\) or \(1-f\), an appropriate unit among \(1-f,f,(1-f)/f\) has residue \(1\) or \(-1\), so the exterior residue vanishes, even for coincidences. This gives (11) for \(\delta\).

One may run the same boundary calculation with \(c\) an indeterminate over \(\mathbf C\). Apply \(u\wedge v\mapsto \log|u|\,d\arg v-\log|v|\,d\arg u\) away from the finitely many exceptional points. This is the differential of \(D\) on a boundary. Thus the two real evaluations in (11) differ by a constant on the punctured plane. It is zero by taking \(c\) to infinity, and continuity gives the exceptional values. This proves (11) for \(D\).

## Removing the quadratic factor

For \(a=a_0+ia_1\in E^\times\) write \(L_a=a_0+Ua_1\), put \(P=U^2+1\) and define
\[
              R(a,b)=L_aL_b/L_{ab}.
\]
If \(a_1b_1\ne0\) then \(R(\infty)=\infty\) and \(1-R=-a_1b_1P/L_{ab}\). The rule below eliminates \(P\) from
\(\mathcal C(a,b,g)=\mathcal H(R(a,b)\wedge L_g\wedge P)\).
It gives zero when \(a_1b_1g_1=0\). Otherwise let \(G=-g_0/g_1,\ A=-a_0/a_1,\ B=-b_0/b_1\). With \(c=ab\) we get
\[
 \mathcal C(a,b,g)=
       -[R(a,b)(G)]+
        \sum_{J=A,B}\left[\frac{C-J}{G-J}\right],                  \tag{12}
\]
where \(C=-c_0/c_1\) and the entire sum is omitted for \(c_1=0\). The sum runs over two entries even if \(A=B\), and repeated-root triples contribute zero. Indeed write \(P\) multiplicatively as \((1-R)L_c\) times a constant. Swap the last two arguments in the first term and use (11). Expand the second term in linear factors. All terms on the right are over **\(F\)**. For example the first argument there is
\[
           \frac{\det(a,g)\det(b,g)}{\det(c,g) g_1},
              \qquad \det(u,v)=u_0v_1-u_1v_0 .
\]
Here \(\det(c,g)=0\) gives a pole, since the numerator of \(R\) cannot share a root with its denominator when \(a_1b_1\ne0\). In repeated-root cases the zero conventions give exactly the omissions in [the script](checks/dyadic.py).

## The explicit chain

In each tetrahedron of the original cycle order the vertices locally as \(0,1,2,3\) and put
\[
       a=[02],\quad b=[13],\quad c=[03],\quad d=[12],\quad
       e=-[01],\quad f=[23],\quad z=ab/(cd),\quad v=ef/(cd)=1-z.
\]
Brackets on pairs of indices denote determinants of the doubled columns. Write the multiplicative group of split rational functions additively in the next identity. Put \(Z_0=L_a+L_b-L_c-L_d,\ V_0=L_e+L_f-L_c-L_d\). The defects from multiplicativity are
\[
 \begin{aligned}
  L_z-Z_0&=-R(a,b)+R(c,d)+R(z,cd),\\
  L_v-V_0&=-R(e,f)+R(c,d)+R(v,cd).
 \end{aligned}
\]
As the vertices run over the chain with their weights, \(\sum w Z_0\wedge V_0=0\) rationally. This cancellation already holds on the free variables consisting of the 28 different determinants up to sign. The check expands the wedge on these formal variables, so applying the linear lift to the individual determinants is legitimate. Signs are torsion.

Define a symbol expression \(X\) by the following instructions for each summand, multiplying its output by the original weight \(w\) and adding.
1. If \(z\in F\), include \(2[z]\).
2. Include \(-\mathcal C(a,b,v)+\mathcal C(c,d,v)+\mathcal C(z,cd,v)\).
3. For \((l,g)=(1,a),(1,b),(-1,c),(-1,d)\) include
\[
             -l\big(-\mathcal C(e,f,g)+\mathcal C(c,d,g)
                  +\mathcal C(v,cd,g)\big).
\]

Indeed the last two steps apply \(\mathcal H(-\wedge P)\) to
\[
       (L_z-Z_0)\wedge L_v+Z_0\wedge(L_v-V_0)
                         = L_z\wedge L_v-Z_0\wedge V_0 .
\]
The last term cancels on summation. For \(z\notin F\) we have \(L_v=1-L_z\) and (11) at \(i,-i\) gives \([z]+[\sigma z]\), where \(\sigma\) fixes \(F\) and negates \(i\). For \(z\in F\) both linear lifts are constant and this is precisely why step 1 is required. The script may replace \(z,v\) in the correction terms by \((cd)\overline{(cd)}\) times those quantities, since this lies in \(F^\times\) as a multiplier and cancels in \(R\) or preserves the linear root. The bar here is \(\sigma\).

It follows that \(D(X)=D(\beta)+D(\sigma\beta)=2D(\beta)\) by the matrix conjugacy and basepoint argument in [the regulator proof](regulator.md). For the boundary, the same calculation gives \(\delta X=\delta\beta+\delta(\sigma\beta)=0\) rationally in the exterior square over \(E\). The rationalized exterior square over \(F\) injects there, giving (10). All 1,490 terms are generated by [dyadic.py](checks/dyadic.py). No comparison of near-equal real numbers is needed.
