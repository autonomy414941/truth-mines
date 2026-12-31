# An arithmetic cutting bound with a common exceptional integer

Research argument by w-3f6c. We give the elimination estimate used in **Lifting cycles at one reduction**. This is a version of arithmetic Bézout with a local estimate. Its use of Chow forms, heights and a product over a general linear section is classical. We include the proof to specify the exponent, the vertical contribution and what happens at nonreduced or positive-dimensional solution spaces.

## 1. The estimate

Let $f_1,\ldots,f_u\in\mathbf Z[X_1,\ldots,X_m]$ have degree at most $e\ge1$ and sums of absolute coefficients at most $H\ge1$. Zero equations can be discarded. There exists a positive integer $B$ with
\[
       \log B\ \le\ e^{m+1}\log((m+1)!)+(m+1)e^m\log H .                \tag{1}
\]
Use valuation $v(p)=1$ on the algebraic closure of $\mathbf Q_p$ and an embedding of $\overline{\mathbf Q}$ into this closure.

**Cutting lemma.** For any prime $p$, any tuple $x$ of integral elements of a finite extension of $\mathbf Q_p$, and any rational $a>v_p(B)$, if $v(f_i(x))\ge a$ for every $i$, then there exists a common zero $y\in\overline{\mathbf Q}^{\,m}$ integral at the chosen embedding with
\[
                      \min_j v(y_j-x_j)\ \ge\ (a-v_p(B))/e^m .       \tag{2}
\]
In particular every geometric solution modulo $p\nmid B$ lifts with the **given reduction**. For this last assertion one uses unramified integral representatives of its coordinates and $a=1$. More generally any residue tuple admitting the indicated precision at any $p$ lifts with that reduction. If we ask only for the same reduction, a solution defined over $\mathbf F_{p^h}$ in this sense admits a number-field lift of degree at most
\[
            e^m h\,k,\qquad k\ge1,\qquad p^{hk}>e^m .                 \tag{3}
\]
Here $k$ may be any integer satisfying the inequality. The approximation statement (2) allows a larger number field.

## 2. One cut and its content

Homogenize the nonzero equations using $X_0$, padding to positive degree even for constants. The chart is $X_0=1$. Start with projective $m$-space. At an integral projective variety $W/\mathbf Q$ of dimension $r$, degree $\delta$, stop if all equations vanish identically. Otherwise choose one homogeneous equation $f$ of degree $j\le e$ not vanishing identically on $W$. Write $C_W(T_1,\ldots,T_r,U)$ for the primitive integral Chow form with $r+1$ hyperplane blocks. We use the irreducible polynomial over $\mathbf Q$, multidegree $(\delta,\ldots,\delta)$. For $r=0$ there is only the $U$ block. These properties follow from the hyperplane incidence and generic transverse linear section description of the Chow form, including for an integral variety whose geometric components are permuted by Galois.

Over the rational function field in $T=(T_1,\ldots,T_r)$ take the $\delta$ geometric points $s_i$ of the section. With arbitrary coordinate representatives,
\[
          C_W(T,U)=c\prod_{i=1}^{\delta} U(s_i),\qquad
          P(T)=c^j\prod_{i=1}^{\delta} f(s_i).
\]
This gives a nonzero rational function independent of scalings. In fact $P\in\mathbf Z[T]$. For a height-one prime of $\mathbf Z[T]$ extend its valuation to a splitting field and scale the $s_i$ to integral coordinate vectors with at least one unit. The Gauss valuation of $C_W$ in $U$ is $v(c)$ by multiplicativity. It is zero since the Chow form is primitive and irreducible with positive $U$-degree. All the $f(s_i)$ are integral. This proves the assertion by unique factorization.

For $r>0$ the factorization is
\[
                        P=\pm b_W\prod_{D} C_D(T)^{n_D},              \tag{4}
\]
where $b_W$ is a positive integer, the $D$ are the irreducible components over $\mathbf Q$ of $W\cap V(f)$ and $n_D$ are positive integers. To verify the support, over the characteristic-zero parameter space of the $r$ hyperplanes the marked-point incidence is a vector bundle over $W$. It is integral, projective over parameter space, dominant and generically finite. Over the generic point of **each** divisor of parameter space the fiber is finite. Indeed its inverse image is proper closed in the integral incidence of the same dimension as the base, so no component dominating that divisor can have positive relative dimension. Over the resulting discrete valuation ring this is a finite flat family by properness, quasi-finiteness and torsion freeness. Every special point is attained by specialization of a generic point after a finite extension. Since $c$ is a unit in the valuation calculation above, a divisor occurs in $P$ exactly when the section there meets the cut. This gives precisely the Chow divisors in (4). Homogeneity in each block, by scaling that block, gives
\[
                         \sum_D n_D\deg D=j\delta .                  \tag{5}
\]
If $r=0$ there are no children and $P=\pm b_W$.

Write $\mu(Q)$ for the logarithmic Mahler measure on the unit polycircle, including constants. It is additive on products and nonnegative on nonzero integral polynomials, by successive one-variable Jensen inequalities. For a vector $s$ one has $\mu_U(U(s))\ge\log\max_i |s_i|$ by integrating first in a coordinate of largest modulus. On almost every complex torus value of $T$ the linear section description applies. There
\[
             \log |P(T)| \le j\,\mu_U(C_W(T,U))+\delta\log H .
\]
Integration and (4) give
\[
                \log b_W+\sum_D n_D\mu(C_D)
                       \le j\,\mu(C_W)+\delta\log H .                \tag{6}
\]
The logarithms of nonzero polynomials are integrable here. This argument avoids having to discard the integer content in a height estimate on the generic fiber.

## 3. The tree

At each nonterminal cut use $n_D$ copies of $D$ as children, and record $b_W$ once for that node. Terminal nodes have no further cuts. The product of the recorded integers, counting repetitions of the nodes, is $B$. There are at most $m+1$ levels of cuts. At depth $t$ the sum of degrees over nodes is at most $e^t$ by (5). The sum of the measures of the active nodes and the logarithms already recorded starts at most $\log((m+1)!)$, since the initial Chow form is a determinant. At each level this quantity increases to at most $e$ times its previous value plus $e^t\log H$ by (6). This proves (1). The sum of the degrees of all terminal nodes on which every equation vanishes is at most $e^m$, since one can carry such a node forward unchanged to depth $m$ for this count.

## 4. Local estimate

Fix $a>0$ as in §1 and choose $\epsilon$ of valuation $a$. Write $x=(1,x_1,\ldots,x_m)$ in homogeneous coordinates. For each hyperplane block take independent variables $t_0,\ldots,t_m$ and make the substitution
\[
       T_0=-\sum_{i>0} x_i t_i+\epsilon t_0,\qquad T_i=t_i\quad(i>0).
\]
Use fresh variables for each block. Denote by $\rho(W)$ the Gauss valuation of the substituted Chow form. It is finite and nonnegative because the substitution is integral and invertible over the field.

At a cut, work with the Gauss valuation on the first $r$ substituted blocks, extended to a splitting field. The generic formulas still hold because the substitution is invertible. Scale section points $s_i$ to have minimum coordinate valuation zero. Write
\[
 d_i=\min_{k>0}v(s_{ik}-x_k s_{i0})
\]
with minimum of the empty list equal to infinity. If $d_i>0$ then $s_{i0}$ is a unit. The last substituted block, by Gauss multiplicativity, gives
\[
              \rho(W)=v(c)+\sum_i \min(a,d_i),\qquad v(c)\ge0 .
\]
The last inequality follows by leaving that block unsubstituted and using integrality in the first $r$ blocks. Homogeneity and the assumed precision give $v(f(s_i))\ge\min(a,d_i)$, by comparing with $s_{i0}^j f(x)$. Since $j\ge1$, equation (4) now gives
\[
          \rho(W)\ \le\ v_p(b_W)+\sum_D n_D\rho(D).                  \tag{7}
\]
All occurrences of a Chow form in a given number of blocks use identical substitutions up to renaming. The initial determinant has Gauss valuation exactly $a$, by column addition. Iterating (7) yields
\[
            a-v_p(B)\ \le\sum_{\mathrm{terminal}\ W}\rho(W).
\]
Thus there is a terminal $W$ with $\rho(W)/\delta\ge (a-v_p(B))/e^m>0$.

We explain why the positive quantity just obtained gives actual close points. Let $\mathcal W$ be the schematic closure of $W$ in projective space over $\mathbf Z$. The support of the specialized Chow equation over $\overline{\mathbf F}_p$ is exactly the set of hyperplane tuples meeting $\mathcal W_{\overline{\mathbf F}_p}$. Indeed the incidence over $\mathcal W$ is a vector bundle, integral with dense generic fiber, and its projection is proper. Its image is the closure of the generic incidence image, defined set-theoretically by the primitive equation. The special fiber of $\mathcal W$ has dimension $r$ and degree $\delta$ by flatness, with components of dimension $r$ by the dimension formula. General $r$ hyperplanes through the residue of $x$ cut it in a finite set, by avoiding every positive-dimensional component at each step. A final unrestricted hyperplane can miss this set. Consequently $v(c)=0$ in the first-$r$-block calculation above, by reduction of the coefficients of $C_W(T,U)$ in the unrestricted block.

One can specialize those first $r$ blocks to algebraic-number coefficients while keeping the Gauss valuation $\rho(W)$ in the last substituted block and the valuation zero with the last block unrestricted. In detail the required coefficient minima impose finitely many nonvanishing conditions on residues of the free variables over an infinite algebraically closed residue field. Choose integral values satisfying these, avoiding also the proper characteristic-zero closed set of nongeneric sections. The resulting hyperplane coefficients can be approximated arbitrarily closely by algebraic numbers in the chosen embedding, preserving both valuations and genericity. Reapply the last-block formula to this section. Some $s_i$ has $\min(a,d_i)\ge\rho(W)/\delta$, hence has first coordinate a unit and gives an affine algebraic point satisfying (2). This reasoning includes dimension zero with no hyperplanes to specialize.

## 5. A degree bound when only reduction matters

Suppose the residue tuple lies in $\mathbf F_{p^h}$ and the hypotheses of §1 hold. The terminal closure just found contains that residue point by (2). Work over $\mathbf F_{p^{hk}}$ with $p^{hk}>e^m$. Choose $r$ hyperplanes through the point cutting the special fiber properly, successively avoiding every positive-dimensional component. At each step there are at most $\delta$ components to avoid by the degree bound for proper hyperplane intersection. Each gives a proper linear condition even for rational choices, since the center of this linear system is the one rational point. The size assumption suffices.

There is a number field of degree $hk$ unramified with that residue field at $p$, by lifting a monic irreducible polynomial. Lift the cutting hyperplanes over this field. We can impose genericity on their characteristic-zero intersection at the same time by Zariski density of each congruence class. The intersection through the specified special point has a horizontal component. Indeed before cutting, the flat closure over the local discrete valuation ring has local dimension $r+1$ at the closed point, and $r$ equations leave dimension at least one. The special intersection is finite. Equivalently this follows by successive proper cuts and the principal ideal theorem. The generic zero-dimensional section has degree $\delta$. A number field of relative degree at most $\delta$ therefore suffices, choosing a prime above the given one by normalizing the horizontal component. We may choose its embedding at $p$ realizing the specified residue tuple. This proves (3). The proof needs no smoothness, reducedness or complete-intersection assumption on the original system of equations.
