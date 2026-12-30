# A sharp residue-degree bound independent of cyclotomic exponents

## Theorem 10

Let $p$ be an odd prime, $E$ an extraspecial group of exponent $p$ and order $p^{1+2r}$ as in [Theorem 1](determinants.md), and $O=\mathbb Z_p[\zeta_p]$, $\pi=\zeta_p-1$. Put $t=1+T$. Consider a normalized tuple, with linear coordinates 1, whose nonlinear coordinate has the form
$$
 s(t)=U(T)\prod_{i=1}^b P_i(\zeta_p^{c_i}t^{e_i})^{m_i}
 \quad\text{in }\operatorname{Frac}(O[[T]])^\times.
 \tag{10.1}
$$
Here $U\in O[[T]]^\times$, $c_i,m_i\in\mathbb Z$, $e_i\in\mathbb Z_p\setminus\{0\}$, $P_i\in\mathbb Q_p[X]\setminus\{0\}$ of degree at most $R\ge1$. For any finite $A/\mathbb Q_p$ let $f_A$ denote its absolute residue degree. Write
$$
 B_p(R)=\max\left\{R,\ p\left\lfloor R/(p-1)\right\rfloor\right\}.
$$

A single normalized unit in $\mathbb Z_p[[T]][E]$ realizes the tuple **if and only if** for every $A$ with $f_A\le B_p(R)$ and every $y\in1+\mathfrak m_A$ at which the expression and its conjugates are defined and nonzero, the specialized tuple is realized by a unit in $O_A[E]$. It suffices to impose the following weaker tests.

1. Require unit valuations in all nonlinear coordinates at those $y$.
2. Require full integral determinant lifts at primitive $p$-power roots of unbounded order, with the coefficient ring of each root.

The bound $B_p(R)$ is the least possible uniform bound for (10.1), even with the full integral tests. The examples showing sharpness are local fractions. For **motivic** Euler quotients we obtain a linear upper bound in the rank and a linear lower bound as rank and base vary. We make no assertion of exact sharpness in the motivic subclass.

## 1. A field of definition for any pole

We use a local fact independent of the group ring. Suppose $y\in1+\mathfrak m_{\overline{\mathbb Q}_p}$ satisfies $P(\zeta_p^c y^e)=0$ for a polynomial of degree at most $R$. The open unit disc here means the points of positive valuation after subtracting 1. Let
$$
 \alpha=\zeta_p^c y^e,\quad D=\mathbb Q_p(\alpha),\quad
 e=p^k u,\ u\in\mathbb Z_p^\times,\quad
 H=D(\mu_{p^{k+1}}),\quad J=H(\alpha^{1/p^k}).
$$
The binomial series on principal units gives an automorphism for exponent $u$, with inverse exponent $1/u$. Since $J$ contains all $p^k$th roots of $\zeta_p^{-c}\alpha$, it contains $y$. We show $f_J\le B_p(R)$.

The extension $J/D$ is Galois. Put $V=\operatorname{Gal}(J/H)$, a subgroup of $\mu_{p^k}$ by the action on a chosen radical. Conjugation on $V$ by an element of $\operatorname{Gal}(J/D)$ is raising to its cyclotomic character $\chi$ modulo $p^k$, as follows by acting on the radical. Let
$$
 a=\max\{\,i:0\le i\le k,\ \mu_{p^i}\subset D\,\}.
$$
When $a<k$ choose an element with $\chi-1$ of valuation $a$. The commutator subgroup then contains $V^{p^a}$. For $a=k$ this inclusion is automatic. Residue-field Galois groups are cyclic, so the image of $V$ on the residue field has order $f(J/H)\le p^a$. Also
$$
 f_H\ \le\ [H:\mathbb Q_p(\mu_{p^{k+1}})]\
 \le\ [D:\mathbb Q_p]/\varphi(p^a)
$$
since the cyclotomic field is totally ramified. If $a=0$ this gives $f_J\le [D:\mathbb Q_p]\le R$. If $a>0$ it gives
$$
 f_J\le p^a\left\lfloor R/((p-1)p^{a-1})\right\rfloor
       \le p\left\lfloor R/(p-1)\right\rfloor .
$$
This proves the claim. In particular a coefficient field $D$ containing no primitive $p$th root gives the smaller bound $[D:\mathbb Q_p]$ for every exponent, however divisible by $p$.

## 2. Detection

If a reduced denominator has a zero in the disc, it comes from a factor of (10.1). Section 1 gives a field $J$ of allowed residue degree containing the zero and $\zeta_p$. Points of $1+\mathfrak m_J$ approaching the pole contradict unit valuations, since the reduced numerator is nonzero there. We may omit every point where some factor or conjugate vanishes. There are only finitely many, by the description in §1. Weierstrass preparation in $O[[T]]$ therefore gives $s\in O[[T]][1/p]$. If the minimum coefficient valuation were negative, factoring out the corresponding power of $\pi$ and applying preparation would give a negative valuation at $\xi-1$ for all sufficiently high conductor roots $\xi$. Indeed the valuation contribution of a distinguished polynomial of degree $h$ is $h\,v_p(\xi-1)$ for those roots, which tends to zero.

Consequently $s\in O[[T]]$. The full integral tests say $s(\xi)-1\in p^r\pi(O\otimes\mathbb Z_p[\xi])$, keeping the two roots independent. Write $p^r\pi O=\pi^l O$ with $l=(p-1)r+1$. Reduction modulo $\pi$ first shows $s-1\in\pi O[[T]]$, since the test modulo $\pi$ truncates at $T^{\varphi(p^j)}$ for roots of order $p^j$. Divide by $\pi$ and repeat $l$ times. Thus $s-1\in p^r\pi O[[T]]$ and Theorem 1 gives the simultaneous lift. Conversely such a lift specializes to a unit at every principal unit where the tuple is evaluated. This proves both forms of the test since the fields of the torsion characters have residue degree one.

## 3. Necessity of the bound in the local category

First an example requiring residue degree $R$. Take an unramified extension of degree $R$ and let $b$ be an integral unit whose residue generates its residue field. Let $P$ be the minimal polynomial of $\alpha=1+pb$. Its degree is $R$ since the residues of $b$ separate the conjugates. If $R\nmid f_A$, every $y\in1+\mathfrak m_A$ satisfies $v_p(P(y))\le R$. A closer approximation to any conjugate than valuation 1 would put the corresponding generator in the residue field. Hence
$$
 s(t)=1+\frac{p^{R+r+1}}{P(t)}
$$
passes even the full integral test over every such $A$. The value differs from 1 by a scalar in $p^{r+1}O_A$, which suffices by Theorem 1. It has a pole over a field of residue degree $R$. The same example for $R=1$ also handles the vacuous bound zero.

For the second term of $B_p(R)$ take any $m\ge1$ with $(p-1)m\le R$. Let $D$ be the compositum of the unramified degree-$m$ extension and $\mathbb Q_p(\zeta_p)$. Choose $\bar b$ of degree $m$ over $\mathbb F_p$ with nonzero trace. For instance a normal basis generator has these two properties. Let $b$ be its Teichmüller lift. Set
$$
 \alpha=1+\pi^p b,\qquad P=\operatorname{minpoly}_{\mathbb Q_p}(\alpha).
$$
The distinct conjugates have pairwise differences of valuation exactly $p/(p-1)$. Indeed their first residues after subtracting 1 and dividing by $\pi^p$ are $c\,\bar b^{p^i}$ for $c\in\mathbb F_p^\times$, $0\le i<m$. Equality of two such residues forces equality of the scalars by taking traces, and then equality of the indices. Hence $\deg P=(p-1)m$ and $\mathbb Q_p(\alpha)=D$.

Suppose $v_p(y^p-\alpha)>p/(p-1)$ for $y\in1+\mathfrak m_A$. Every automorphism fixing $A$ fixes $\alpha$ by the strict inequality and the separation just proved. Thus $D\subset A$. Necessarily $v_p(y-1)=1/(p-1)$, by expanding $y^p-1$. Writing $y=1+\pi w$, reduction of $(y^p-\alpha)/\pi^p$ gives
$$
 \bar w^p-\bar w=\bar b ,
$$
since $p/\pi^{p-1}\equiv-1\bmod\pi$. Over $\mathbb F_{p^m}$ this equation has degree $p$ for each root. The $p^m$th power map translates the root by the nonzero trace of $\bar b$. Thus $pm\mid f_A$. The argument applies to every conjugate. It follows for $pm\nmid f_A$ that $v_p(P(y^p))\le pm$. In particular
$$
 s(t)=1+\frac{p^{pm+r+1}}{P(t^p)}
$$
passes the full test for every such $A$. It has a pole over the unramified degree-$p$ extension of $D$, by lifting a simple root of the displayed residue equation. That field has absolute residue degree $pm$. Both examples have form (10.1) by taking the numerator polynomial to be $P$ plus a constant. This establishes the sharp bound.

## 4. Application to Euler quotients

For a rank-$R$ motive with local polynomials in $\mathbb Q_p[X]$, the normalized central unramified quotients in [Theorems 6](unramified.md), [7](symmetric-powers.md) and [9](degree.md) have form (10.1). The dimension of a nonlinear representation enters through a multiplicity $m_i$ and does not increase the bound. The norm of a place affects $e_i$ and may make the distinguished degree in $T$ arbitrarily large, without changing $B_p(R)$.

There is also a rank-$4d$ version of Theorem 9 if the base field may vary with $d$. Use the base $FK$ of that proof, the tower $FLK_\infty/FK$, and the Hecke motive with coefficients restricted from $F$ to $\mathbb Q$, tensored with $M_\Delta$ over $F$ and then base changed to $FK$. Omit the restriction of scalars in the **base field** from $F$ to $\mathbb Q$. The Chebotarev primes in §4 there are already of degree one over $\mathbb Q$ in $F$, and the two choices of places of $FK$ lie over the same prime of $F$. The automorphism inverting $\mu_{11}$ can fix $F$ because $F$ is unramified at 11 while $K$ is totally ramified. Both places thus have identical motive polynomials. In §5 the multiplicity $4d$ is replaced by 2, still a unit at 11, and every other calculation is unchanged. As $[FK:K]$ is prime to 11 the tower has the same group. Thus characters in residue degrees below $d=R/4$ can all miss the obstruction even for these weight-11 motives and higher twists. The version of Theorem 9 with fixed base and tower has rank $8d^2$.

The [finite-field checks](checks/degree.py) also test the separated first residues and the first return of residue Frobenius in §3 for $p=11$ and $m=13,17,19$. They use the additive recursion for a root of $Y^p-Y-\bar b$ in the extension of degree $p$ over the field of degree $m$.
