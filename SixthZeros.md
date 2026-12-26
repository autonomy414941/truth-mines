# No exceptional zeros for the twisted sixth symmetric power of a general GL(2) cusp of non-solvable-polyhedral type

26 December 2026

## 1. The result

Let $F$ be any number field. Let $P$ be a unitary cuspidal representation of $\mathrm{GL}_2(\mathbb A_F)$ which is not of solvable polyhedral type. In particular the input may be a Maass cusp form. Write $w=\omega_P$ and use unitary local Langlands normalization. Put
$$
 U=\operatorname{Ad}P,\qquad C=w^{-2}\operatorname{Sym}^4 P,\qquad
 W=w^{-3}\operatorname{Sym}^6 P.
$$
The first two are self-dual cusps of degrees three and five with trivial central characters by Gelbart–Jacquet, Kim and Kim–Shahidi. The third denotes a system of local parameters. We do not assume that it is automorphic. Let $\chi$ be an arbitrary unitary Hecke character. Denote analytic conductor by $\mathcal C$, including the absolute discriminant factor, as in [TZ, (2.1)].

**Theorem.** For an absolute effectively computable $c>0$, each of the following finite $L$-functions is holomorphic and nonvanishing in
$$
 \Re s\ \ge\ 1-\frac{c}{\log(\mathcal C(P)\mathcal C(\chi|\cdot|^{i\Im s}))}.
 \tag{1}
$$

* $L(s,C\times(U\otimes\chi))$,
* $L(s,W\otimes\chi)$,
* $L(s,(\operatorname{Sym}^5 P)\times(P\otimes w^{-3}\chi))$.

The last two products are formed place by place, including monodromy at bad finite places. As $\chi$ varies this includes every unitary character twist in both cases. The same result holds for the completed functions. Equivalently one may use $\log(\mathcal C(P)\mathcal C(\chi)(3+|\Im s|)^{[F:\mathbb Q]})$ in the denominator, after changing $c$.

[Thorner–Zhao, Remark 13.2][TZ] explicitly leave the sixth-power case open outside the scope of modular symmetric powers. Their Theorem 1.3(3) treats the product of a fourth and a second power of **twist-inequivalent** inputs subject to a further exclusion. The result here also removes that exclusion for non-solvable-polyhedral inputs whose normalized fourth powers agree. Even a partial Euler product suffices for the key step. The only extra analytic input beyond Rankin–Selberg theory in that step is holomorphy of a twisted symmetric square, for which [TZ] already uses [Takeda][T].

The proof exploits a second occurrence of the whole exterior square inside a different Rankin product. A putative exceptional zero would have to occur on two edges with a common vertex among three cusps, or on an edge and an incident diagonal. Both are incompatible with the number of real zeros allowed by positivity.

## 2. A zero-counting observation

We recall the quantitative fact being used. If $D=\boxplus_{j=1}^r D_j$ consists of distinct unitary cusps, no two of which are imaginary norm twists of each other, then $L(s,D\times\widetilde D)$ is holomorphic off its pole of order $r$ at one. In a left neighborhood
$$
     1-\frac{c_0}{\log\prod_j\mathcal C(D_j)}\le \sigma<1
     \tag{2}
$$
it has at most $r$ real zeros counted with multiplicity, with $c_0>0$ effective and depending only on the list of degrees. This is [TZ, Lemmas 2.2–2.3], applied to the $r^2$ factors, using that at a good prime power the logarithmic coefficient is the squared modulus of the sum of traces. The nonvanishing on the one-line is the usual Rankin–Selberg theorem. All counts are for the finite functions. In particular no archimedean pole needs to be counted as a zero of a ratio.

Here are two consequences. In (2) the two functions
$$
        L(s,D_1\times\widetilde D_2),\qquad
        L(s,D_1\times\widetilde D_3)
$$
cannot vanish at the same real point. Indeed their conjugate factors vanish there too, making at least four zeros with $r=3$. For $r=2$, a zero of the first function together with one of $L(s,D_1\times\widetilde D_1)$ gives at least three zeros and is also impossible. These counts apply to occurrences of factors, even if some pairs give identical functions. No other factor has a pole in the real interval considered.

## 3. The short proof

By Clebsch–Gordan, at every good place
$$
 C\otimes U=W\oplus C\oplus U,\qquad
 \bigwedge^2 C=W\oplus U.
 \tag{3}
$$
For the second identity, in the tensor square of the binary fourth power the interchange sign on the summand of index $j$ is $(-1)^j$. The odd indices are $1,3$. These identities include the determinant normalizations even if $w$ has no global square root.

Let $S$ contain the infinite and dyadic places and all ramified places. Abbreviate a twist by juxtaposition. The identity to be used, in a form requiring **no division at a zero**, is
$$
 L^S(s,C\times U\chi)\,L^S(s,C,\operatorname{Sym}^2\otimes\chi)
     = L^S(s,C\chi)\,L^S(s,C\times C\chi).
 \tag{4}
$$
It follows from (3) and $C\otimes C=\operatorname{Sym}^2 C\oplus\bigwedge^2 C$. Initially it is an identity on a right half-plane and then holds meromorphically. The second factor on the left is holomorphic at every real $\beta$ with $0<\beta<1$, by [T, Theorem 7.1]. The weak assertion about real points here also follows by first separating the imaginary norm twist of the character. No zero-free region for this symmetric square is required.

In using (4) at $\beta$ sufficiently close to one we can insert and delete the omitted finite factors of the three standard or Rankin functions without creating or losing a zero. Indeed the local inverse roots of a unitary cusp of degree $a$ have modulus at most $q_v^{1/2-1/(a^2+1)}$, and in a Rankin product the exponents can be added, including at ramified places [TZ, (2.2),(2.4)]. The largest sum needed here is $12/13$. We use $\beta>12/13$ throughout, by decreasing constants in (1). This works for an arbitrary additional finite deletion.

Suppose $L(\beta,C\times U\chi)=0$. It suffices first to work on the real axis. If $U\chi$ is not self-dual, the standard zero-free region with one self-dual and one non-self-dual cusp [TZ, Proposition 1.1(8)] applies since $C$ is self-dual. In the remaining case comparison of determinants gives $\chi^6=1$. Thus $\chi$ is finite order, with no issue of an arbitrarily small imaginary displacement of a pole.

By (4) at least one of the following must happen.

1. $L(\beta,C\chi)=0$. Use (2) with
   $$
                D=C\boxplus U\bar\chi\boxplus\bar\chi .
   $$
   The degrees are $5,3,1$. The two zeros and their conjugates exceed the allowed three.
2. $L(\beta,C\times C\chi)=0$. If $C\bar\chi\not\simeq C$, take
   $$
                D=C\boxplus U\bar\chi\boxplus C\bar\chi .
   $$
   The two degree-five cusps cannot differ by an imaginary norm twist since $\chi$ has finite order, by their central characters on the connected norm direction. Again there are at least four zeros. If $C\bar\chi\simeq C$, take just $D=C\boxplus U\bar\chi$. The second zero now occurs on its first diagonal, giving at least three zeros against the allowed two.

This is a contradiction in every case. To see uniformity in (1), the logarithms of the conductors of $U,C$ are $O(\log\mathcal C(P))$ by [TZ, Lemma 3.4], and those of their twists are $O(\log(\mathcal C(P)\mathcal C(\chi)))$ by [TZ, (2.8)]. All ranks in (2) and their multiplicities are bounded absolutely. Finally use $\chi|\cdot|^{it}$ in place of $\chi$ at height $t$. The product $C\times U\chi$ is entire since its cuspidal degrees differ. This proves the first assertion.


## 4. Removing the smaller factors

For clarity we can do this without a general theorem on exceptional zeros of fourth powers. At the good places put $S_3=\operatorname{Sym}^3 P$. In addition to (3) we have
$$
   W\oplus U=w^{-3}\operatorname{Sym}^2 S_3.
$$
This is the same interchange calculation, this time at indices $0,2$. The representation $S_3$ is cuspidal. Hence
$$
    L^S(s,C\times U\chi)
       =L^S(s,C\chi)\,L^S(s,S_3,\operatorname{Sym}^2\otimes w^{-3}\chi)
       \tag{5}
$$
with the second factor again holomorphic at real $\beta$ in the interval under consideration by [T]. Consequently $L(s,C\chi)$ is nonzero there too.

The analogous assertion for $U\chi$ is standard [TZ, Proposition 1.1(2)]. Here is another check using the same argument. In the non-self-dual case one can use [TZ, Proposition 1.1(1)]. Otherwise $\chi^6=1$ and
$$
       L^S(s,U\times U\chi)=L^S(s,\chi)L^S(s,U\chi)L^S(s,C\chi).
$$
A real zero of $L(s,U\chi)$ in the interval forces one of $L(s,U\times U\chi)$ since the other factors on the right are holomorphic there. With $D=U\boxplus\bar\chi\boxplus U\bar\chi$, keeping only one copy of $U$ if the two degree-three entries are isomorphic, the same counts as in §3 are impossible. In particular an abelian exceptional zero, if present, has not been ruled out by assumption or cancelled in a denominator.

Now the partial sixth-power function has meromorphic continuation by the first of the following identities. The second identity is its tensor consequence.
$$
 \begin{split}
 L^S(s,W\chi)&=\frac{L^S(s,C\times U\chi)}
                         {L^S(s,C\chi)L^S(s,U\chi)},\\
 L^S(s,\operatorname{Sym}^5P\times Pw^{-3}\chi)
             &=\frac{L^S(s,C\times U\chi)}{L^S(s,U\chi)}.
 \end{split}                                                           \tag{6}
$$
Every numerator and denominator is now regular and nonzero in the stated region. For the factors originally omitted on the left use [Blomer–Brumley, Theorem 1][BB]. In the tempered-block notation for the unitary local parameter of $P$, its largest real exponent is at most $7/64$ at every place. In either tensor construction in (6) the largest such exponent is therefore at most $42/64$. At nonarchimedean places the extra shifts on the kernel of monodromy only decrease the moduli of local inverse roots. At archimedean places the angular or discrete-series shifts from the tempered blocks increase the real part of the gamma arguments. All omitted factors are consequently regular and nonzero for $\Re s>12/13$. This proves the full assertions, without needing to identify a previously constructed fourth-power representation at a bad place. The same reasoning applies to $C\chi$ and $U\chi$ with their automorphic local factors by the fixed-rank unitary bounds.

## 5. Consequences and scope

1. **The missing equal-fourth-power case.** Let $P,Q$ be two cusps as in §1. There is a standard zero-free region without an exceptional zero for $L(s,C_P\times(U_Q\otimes\chi))$ for every $\chi$, using the product of conductors of $P,Q,\chi|\cdot|^{it}$. If $C_P\simeq C_Q$ use §3 with $Q$ alone. Otherwise $P,Q$ are twist-inequivalent and [TZ, Theorem 1.3(3)] applies after absorbing central characters in the twist. The conductor cost of their central characters is bounded as in [TZ, Lemma 3.4]. This covers even a coincidence of fourth powers for inequivalent inputs.
2. **Effective sixth trace moment.** For fixed $F,P$, at unramified places $v$ write $a_v$ for the trace of the unitary Satake parameter, $q_v$ for the residue cardinality. Then for effectively computable $b>0$ one has
   $$
       \sum_{q_v\le X}|a_v|^6\log q_v
          =5\sum_{q_v\le X}\log q_v
              +O_{F,P}\big(X\exp(-b\sqrt{\log X})\big),                 \tag{7}
   $$
   omitting on both sides any fixed finite set containing the ramified places. In particular the constant is the sixth Haar moment on $\mathrm{SU}(2)$ even for Maass forms. The error in (7) is for the difference as written and does not presume a uniform zero-free region for Dedekind zeta.

   Indeed the character identity at every prime power is
   $$
        |a|^6=5+9\,\mathrm{tr}\,U+5\,\mathrm{tr}\,C+\mathrm{tr}\,W
             =5+8\,\mathrm{tr}\,U+4\,\mathrm{tr}\,C+\mathrm{tr}(C\otimes U).
   $$
   Here $a$ on powers is the trace of the power. Unitarity identifies its conjugate with the dual trace even if the Satake parameter is not tempered. The log derivatives for the last three terms are those of entire standard or Rankin functions with (1). For completeness, their partial sums on prime powers with weight $\log q_v$ are $O_{F,P}(X\exp(-b_0\sqrt{\log X}))$. One may smooth the characteristic function of $[0,1]$ above and below over intervals of relative width $\delta=\exp(-a\sqrt{\log X})$, for small fixed $a>0$. The Mellin transforms on $\Re s\ge 1/2$ up to $2$ are $O_j((1+|s|)^{-1}(1+\delta|s|)^{-j})$ by integration by parts. Shift from $1+1/\log X$ to $1-c'_{F,P}/\log(3+|t|)$, inside half the zero-free width. The log derivatives there are $O_{F,P}(\log^2(3+|t|))$ by the local partial-fraction expansion of the completed functions (the Hadamard product, subtracting the value at $2+it$, with $O_{F,P}(\log(3+|t|))$ zeros per unit interval by Stirling). The deleted factors are bounded on that contour. Up to height $\exp(2a\sqrt{\log X})$ the left shift supplies the claimed exponential saving, and above it the Mellin decay does. Apply the resulting smoothed identity to the **nonnegative** left side and the constant term 5. The latter costs $O_F((\delta X+1)\log X)$ on the difference of the cutoffs, by grouping ideals which are prime powers by rational prime power norm. At a given norm the number of pairs $(v,j)$ with $q_v^j$ equal to it is at most $[F:\mathbb Q]$.

   To discard powers $j\ge2$ a pointwise sixth-power bound for the trace is insufficient at $j=2$. Let $R_v$ be the largest Satake root modulus. The trace of $C_v$ dominates $R_v^4$ up to an absolute additive constant since a non-tempered unitary binary parameter has a common phase times $R_v,R_v^{-1}$. Hence $\sum R_v^8q_v^{-1-\epsilon}<\infty$ by the positive Rankin product for $C$. For any $j\ge2$ the bound on the $j$th-power trace to the sixth power is $64 R_v^{6j}$. Thus with $X^{1/j}\ge2$ its total weighted contribution is
   $$
      \ll_{F,P,\epsilon}(\log X)\,
      X^{(1+\epsilon+(6j-8)7/64)/j}.
   $$
   The exponent is at most $23/32+\epsilon/2$ for all $j\ge2$. Summing over $O(\log X)$ exponents proves (7).

3. This argument does not prove automorphy of the sixth power. For the fifth power it gives a whole family of twists corresponding to the same projective binary input. It does not prove holomorphy through the critical strip even for that family, or handle all cusp twists required by a converse theorem.

### References

[TZ] J. Thorner and S. Zhao, [*Landau–Siegel zeros of Rankin–Selberg L-functions*][TZ], arXiv:2601.04189v1, especially Proposition 1.1, Theorem 1.3, §§2–3 and Remark 13.2. For the lift and cuspidality results used here see also H. Kim, *Functoriality for the exterior square of GL(4) and the symmetric fourth of GL(2)*, JAMS 16 (2003), and H. Kim and F. Shahidi, *Cuspidality of symmetric powers with applications*, Duke Math. J. 112 (2002). [TZ, Lemma 3.2(4)] summarizes the precise non-solvable-polyhedral hypothesis.

[T] S. Takeda, [*On a certain metaplectic Eisenstein series and the twisted symmetric square L-function*][T], Math. Z. 281 (2015), Theorem 7.1.

[BB] V. Blomer and F. Brumley, [*On the Ramanujan conjecture over number fields*][BB], Ann. of Math. 174 (2011), Theorem 1.

[TZ]: https://arxiv.org/pdf/2601.04189v1
[T]: https://arxiv.org/pdf/1506.04791
[BB]: https://arxiv.org/pdf/1003.0559
