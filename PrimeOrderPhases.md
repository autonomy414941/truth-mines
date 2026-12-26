# Joint equidistribution of root numbers in prime-order twist families over number fields

26 December 2026

## 1. Statements

Let $F$ be **any number field**, $\ell$ an odd prime, and put
$$
  L=F(\mu_\ell),\qquad d=[L:F],\qquad
  \kappa=(\ell-1)/d,\qquad r=(\ell-1)/2 .
$$
Order the Hecke characters $\chi$ of exact order $\ell$ by the absolute norm of their conductor. One may specify their actual local components at any fixed finite set of places, with values in $\mu_\ell$ and trivial at infinity. Write $\mathcal X(X)$ for this family through $X$. Throughout, a larger finite set can be used by partitioning into finitely many possible local specifications.

**Theorem A.** Let $\pi$ be any unitary cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb A_F)$, $n\ge1$. Write $W$ for the root number with center $1/2$. Then
$$
           \left(W(\pi\otimes\chi),W(\pi\otimes\chi^2),
                              \ldots,W(\pi\otimes\chi^r)\right)          \tag{1}
$$
are jointly Haar equidistributed on $(S^1)^r$ for $\chi\in\mathcal X(X)$. More precisely, the family size is asymptotic to $C X(\log X)^{\kappa-1}$ with $C>0$, and for every nonzero $h\in\mathbb Z^r$
$$
 \sum_{\chi\in\mathcal X(X)}\prod_{j=1}^r W(\pi\otimes\chi^j)^{h_j}
                        \ll_{F,\ell,\pi,S,h} X(\log X)^{\kappa-2}.       \tag{2}
$$
There is no restriction on the central character or on divisibility of $n$ by $\ell$. In particular for the trivial representation of $\mathrm{GL}_1$ this gives the joint distribution of the first half of the conjugate Gauss root numbers. One should not include the other half for that representation, since those are determined by conjugation.

Only the local parameter rule and a unitary Hecke determinant are needed. Namely take a system of local Weil–Deligne parameters (Weil at infinity) of common positive dimension $n$, unramified almost everywhere, with determinant a unitary Hecke character. Take for $W$ the phase of the product of local epsilon factors at $1/2$ for the standard global additive character. Then (1)–(2) still hold, without a global continuation assumption. In particular they apply to the **actual local fifth symmetric powers of every unitary cuspidal $\mathrm{GL}_2$ over $F$**, with $n=6$ and determinant $\omega_\pi^{15}$, and to non-self-dual $\mathrm{GL}_3$ in dimension three. This statement about local constants makes no automorphy assertion about the fifth power.

There is a stronger uniform cancellation in one of the two cases of (2). A local weight at a finite place away from a fixed sufficiently large set $S$ is any complex number of modulus at most one attached to that prime and a nontrivial residue character of order $\ell$ there. Take the product over just the ramified places outside $S$, using the inverse of the unit part of $\chi$ to label the residue character.

**Theorem B.** If $J=n\sum_j jh_j$ is nonzero modulo $\ell$, (2) holds even after inserting **arbitrary local weights**, with constant independent of the weights and $h$. They may depend on $X$. In particular any primes may be removed and one may twist by arbitrary powers of residue evaluations. For $F=\mathbb Q$ the order $X/\log X$ is best possible with this uniformity. If $J=0\bmod\ell$ this uniform version is in general false.

For example, let $\tau_m(\chi)=\sum_{x\bmod m}^*\chi(x)\exp(2\pi i x/m)$. For the fifth-power trace calculation, uniformly for all nonzero integers $w$,
$$
 \sum_{\substack{m\le X\\(m,5w)=1}}\frac1m
      \sum_{\substack{\chi\bmod m\ {\rm primitive}\\ \chi^5=1}}
                   \overline{\chi(w)}\,\tau_m(\chi)^2
                           \ll X/\log(2X).                            \tag{3}
$$
Any additional restriction deleting primes in the conductor is allowed. The trivial modulus contributes 1. This is the determinant-zero Fourier mode with nonzero trace frequency in the companion *An infinite-rank obstruction at the second Poisson summation*, (11)–(12).

**Context.** The conductor-ordered family and the possibility of prescribing local data are classical in counting abelian extensions, compare M. M. Wood, [*On the probabilities of local behaviors in abelian field extensions*](https://arxiv.org/abs/0811.3774). Our subject is the oscillating root numbers. Averages of Gauss sums with **prime** arguments, including their possible secondary biases, are a different problem, compare S. J. Patterson, *The distribution of general Gauss sums and similar arithmetic functions at prime arguments*, Proc. London Math. Soc. 54 (1987), 193–215, and David–Dunn–Hamieh–Lin, [*Quartic Gauss sums over primes and metaplectic theta functions*](https://arxiv.org/abs/2306.11875). Here one varies conductors of characters of a single fixed prime order at all allowed primes. The estimate includes arbitrary changes to the individual local factors when the interaction is nontrivial. It does not give cancellation on prime conductors alone.

## 2. Exact factorization of the family and its phases

Enlarge $S$ to contain infinity, $\ell$, all primes of ramification of the data or different, and enough primes that the ring of $S$-integers is principal. The notation $\pi_{\mathfrak p}$ in the formulas below denotes a chosen generator, independent of the input representation. Fix local characters $\eta_v$ at $S$. At every finite $\mathfrak p\notin S$ choose a generator $\pi_{\mathfrak p}$ of $\mathfrak p$ as an $S$-ideal. For an outside ideal $a$ put $\pi_a=\prod\pi_{\mathfrak p}^{v_{\mathfrak p}(a)}$.

Outside $S$ a character of exponent dividing $\ell$ is tamely ramified. Its conductor $m$ there is squarefree, supported on primes split completely in $L/F$, since exactly there $N\mathfrak p\equiv1\bmod\ell$. At each prime in $m$ choose a nontrivial residue character $\psi_{\mathfrak p}$ of order $\ell$, with the convention $\chi_{\mathfrak p}|_{\mathcal O_{\mathfrak p}^\times}=\psi_{\mathfrak p}^{-1}$. For $a\mid m$ write $\psi_a=\prod_{\mathfrak p\mid a}\psi_{\mathfrak p}$ on elements prime to $a$ outside $S$. The only condition on these choices is
$$
  \psi_m(u)=\eta_S(u):=\prod_{v\in S}\eta_v(u)
                      \qquad(u\in E=\mathcal O_{F,S}^\times).           \tag{4}
$$
Indeed the value on the uniformizer at every $\mathfrak p\notin S$ is then uniquely determined by the principal idele $\pi_{\mathfrak p}$, giving
$$
  \chi_{\mathfrak p}(\pi_{\mathfrak p})=
       \eta_S(\pi_{\mathfrak p})^{-1}
            \prod_{\substack{\mathfrak q\mid m\\ \mathfrak q\ne\mathfrak p}}
                                \psi_{\mathfrak q}(\pi_{\mathfrak p}).
                                                                         \tag{5}
$$
These formulas make the product trivial on $F^\times$ by the chosen generators and (4). The outside bound is $Nm\le X$ divided by the fixed norm of the conductor in $S$, absorbed in $X$ below. Removing the single global trivial character when necessary costs $O(1)$. Condition (4) can be inserted by finite character orthogonality over $E/E^\ell$, introducing a term $\psi_m(u)$ and a constant for each $u$. All subsequent estimates can be made separately on each term.

Write $\omega$ for the determinant and $H=\sum_j h_j$. For $\mathfrak p\mid m$ let
$$
 g_{\mathfrak p}(\psi)=(N\mathfrak p)^{-1/2}
                   \sum_{x\in k_{\mathfrak p}^\times}\psi(x)e_{\mathfrak p}(x),
$$
where $e_{\mathfrak p}(x)$ is the standard local additive character applied to a lift divided by $\pi_{\mathfrak p}$. It is nontrivial on the residue field. By the local epsilon formula (Tate's thesis for characters and multiplicativity on the Weil–Deligne parameter), the factor at $\mathfrak p$ in (1) for the $j$-th twist is
$$
        \omega_{\mathfrak p}(\pi_{\mathfrak p})\,
        \chi_{\mathfrak p}(\pi_{\mathfrak p})^{nj}
                          g_{\mathfrak p}(\psi_{\mathfrak p}^{j})^n .
$$
Indeed twisting by an unramified quasi-character multiplies the epsilon factor of a conductor-one character with this additive convention by its value on the uniformizer. The unramified eigencharacters contribute their determinant. The remaining places outside $S$ have factor one. All factors at $S$ are fixed. Thus the moment is, up to a fixed phase,
$$
   \prod_{\mathfrak p\mid m}
   \left[
     \omega_{\mathfrak p}(\pi_{\mathfrak p})^H
     \eta_S(\pi_{\mathfrak p})^{-J}
     \prod_{j=1}^r g_{\mathfrak p}(\psi_{\mathfrak p}^{j})^{n h_j}
   \right]\,
   \prod_{\substack{\mathfrak p,\mathfrak q\mid m\\\mathfrak p\ne\mathfrak q}}
                            \psi_{\mathfrak q}(\pi_{\mathfrak p})^J .     \tag{6}
$$
The last product is over ordered pairs. In particular if $J=0\bmod\ell$ arbitrary local weights could undo the entire variable phase.

## 3. The residue-character orbits

Fix an identification $\mu_\ell(L)\simeq\mu_\ell(\mathbb C)$, and identify $G=\mathrm{Gal}(L/F)$ with a subgroup of $\mathbb F_\ell^\times$. Above a split $\mathfrak p$, the power symbols
$$
                     (\,\cdot\,/\mathfrak P)_\ell^c,\qquad
                \mathfrak P\mid\mathfrak p,\quad c\in \mathbb F_\ell^\times/G
                                                                         \tag{7}
$$
with fixed coset representatives list all the allowed characters exactly once. In fact the $d$ primes above $\mathfrak p$ give precisely an orbit of size $d$ on the nontrivial characters. Each choice of $c$ thus gives one family of prime labels. By a labeled ideal in family $c$ we mean a squarefree outside ideal supported on split primes with one of these $d$ labels at each prime. Its unweighted count at ideal $b$ is denoted $v(b)$, equal to $d^{\#\{\mathfrak p\mid b\}}$ on the support and zero otherwise.

We use the following elementary analytic facts, giving the details needed for uniformity. If $\alpha\in F^\times$, denote by $\rho_\alpha$ the Kummer character of $L$ corresponding to $\alpha^{1/\ell}$, with arithmetic Frobenius value $(\alpha/\mathfrak P)_\ell$ away from the excluded primes. If $\theta$ is an ideal character of $F$ we write $\theta_L=\theta\circ N_{L/F}$. For one family of labels the exponent $c$ is already incorporated in (7). We have
$$
 \sum_{(b,\psi_b)}\frac{\psi_b(\alpha)\theta(b)}{(Nb)^s}
               = L_L^T(s,\rho_\alpha^c\theta_L)\,U(s).                 \tag{8}
$$
Omit a finite set $T\supset S$ containing the primes of $\alpha$ and the ramification. The right side uses the corresponding omissions. Indeed the linear terms agree at split primes by (7), and every prime of $L$ above a nonsplit prime has relative degree at least two. The quotient has Euler factors $1+O_{F,\ell}((N\mathfrak p)^{-2\sigma})$ for $\sigma=\Re s>1/2$ away from $T$, uniformly on closed substrips for unitary characters. In (8) $\psi_b$ itself is the label, with no additional exponent on it. We will also use this Euler-factor comparison for several families at once, with at most one label in their union at each prime. One then has the product of the corresponding Hecke functions up to the same type of absolutely convergent correction.

### 3.1. Counting and a uniform character estimate

In the full count use (4) and then (8) over the $\kappa$ families with $\alpha=u$, $\theta=1$. For $u\notin E^\ell$ the character $\rho_u$ is nontrivial. Indeed the map $F^\times/F^{\times\ell}\to L^\times/L^{\times\ell}$ is injective by the norm, since $d$ is prime to $\ell$. An $\ell$-th root in $F$ of an $S$-unit is an $S$-unit. Thus only the trivial $u$ gives a pole, of order $\kappa$ at 1, with positive leading coefficient by the Euler factors. The character projector gives it coefficient $1/|E/E^\ell|$. The standard pole Tauberian theorem for nonnegative coefficients (Ikehara–Delange) gives the claimed asymptotic. Alternatively one can shift the smoothed integral as below and remove the smoothing. In particular any fixed specification as in §1 has positive leading constant.

Here and below use constants $A\ge1$, $\gamma>0$ depending only on $F,\ell,S$, which can be increased and decreased respectively. For one family let $e$ be a squarefree ideal in the support. We have
$$
 \sum_{\substack{Nb\le Y\\e\mid b}}v(b)
     = C_0 Y g(e)+O\big((2Ne)^A Y^{1-\gamma}\big),\qquad
       g(\mathfrak p)=\frac{d}{N\mathfrak p+d},\quad C_0>0,             \tag{9}
$$
where $g$ is extended multiplicatively to squarefree ideals. In particular $\sum_{Nb\le Y}v(b)\ll Y$. For the left side of (8) with $\theta$ of exponent dividing $\ell$ and $\rho_\alpha^c\theta_L\ne1$, the corresponding sum over labeled ideals $Nb\le Y$, $e\mid b$, is
$$
          \ll (2Ne\cdot N\mathfrak t)^A Y^{1-\gamma} ,                 \tag{10}
$$
where $\mathfrak t$ is the product of the outside primes in $T$. Here the valuations of $\alpha$ outside $S$ are supported in $T$. A forced prime in $T$ gives the empty sum.

To check the estimates, at a prime forced into the conductor replace the factor $1+B_{\mathfrak p}(N\mathfrak p)^{-s}$ by just its nonconstant term before forming the quotient. This changes the local factor relative to the unrestricted count at 1 by $g(\mathfrak p)$ in (9). Everywhere on $\sigma\ge3/4$ the resulting quotient by the **complete primitive** Hecke function is bounded by $(2Ne\cdot N\mathfrak t)^{O(1)}$, since the omitted and forced factors use only boundedly many monomials per prime. The conductor norm over $L$ is $\ll (2N\mathfrak t)^{O(1)}$ by tameness away from $S$ and finiteness of the local characters of exponent $\ell$ at $S$. The usual Hecke functional equation, Stirling and Phragmén–Lindelöf bound the Hecke function, away from its possible pole, by a fixed polynomial in the conductor norm and $2+|\Im s|$ on $3/4\le\sigma\le2$. These statements only require the fixed field and a fixed archimedean type.

Use a smooth majorizing cutoff equal to one up to $Y$ and zero past $(1+\eta)Y$, with $i$-th derivative $O_i(\eta^{-i})$ in the scaled variable. Mellin inversion and a shift to $3/4$ give the residue with relative error $O(\eta)$ and an error $O((2Ne\cdot N\mathfrak t)^A Y^{3/4}\eta^{-B})$ for fixed $B$. The absolute coefficients grouped by integer norm are $\ll_\epsilon n^\epsilon$, by the divisor bound in fixed degree. The removal costs $\ll_\epsilon (1+\eta Y)Y^\epsilon$. Take $\eta=Y^{-\beta}$ for a sufficiently small fixed $\beta>0$ and then $\epsilon<\beta/2$. This proves (9)–(10), including sharp truncation.

### 3.2. Nontrivial correlations within one family

Suppose $J\ne0\bmod\ell$. For coprime labeled ideals $a,b$ in one family put
$$
      C(a,b)=\big(\psi_a(\pi_b)\psi_b(\pi_a)\big)^J ,
$$
and set this to zero if the ideals are not coprime. Labels are included in $a,b$. Partition the $a$'s by the value of $\psi_a$ on $E/E^\ell$. For two **different labeled ideals** $a,a'$ in the same part, the correlation in $b$ is
$$
 \sum_{\substack{(b,\psi_b)\\Nb\le Y,\ e\mid b}}
              C(a,b)\overline{C(a',b)}
            \ll (2Ne\cdot Na\cdot Na')^A Y^{1-\gamma}.                  \tag{11}
$$
In this sum omit the primes dividing $aa'$. Indeed
$$
 \alpha=(\pi_a/\pi_{a'})^J,\qquad
       \theta(b)=\big(\psi_a(\pi_b)/\psi_{a'}(\pi_b)\big)^J
$$
give (10). The common restriction on $E$ makes $\theta$ a genuine Hecke character by the principal-ideal rule, with trivial components in $S$. Equivalently apply (5) to the quotient of the two label systems, raised to $J$.

We verify the needed nontriviality in all cases.

* For the same ideal with distinct labels, $\rho_\alpha=1$ and $\theta$ is ramified at a prime of differing labels. The norm pullback stays nontrivial, since $d$ is prime to $\ell$.
* For distinct underlying ideals, $\alpha$ has valuation prime to $\ell$ at a prime of their symmetric difference, hence $\rho_\alpha$ has order $\ell$. If $d>1$ then $\rho_\alpha^c$ cannot equal $\theta_L^{-1}$. The latter is invariant under $G$, and a nonidentity element of $G$ acts on the Kummer character by its nontrivial cyclotomic exponent, since $\alpha$ lies in $F$.
* For $d=1$ it matters that the two labels are in the **same** family $c$. Here $L=F$. At a prime dividing $a$ but not $a'$ the two characters $\rho_\alpha^c$ and $\theta$ have the same nontrivial tame restriction, so their product has exponent $2cJ$ up to a common sign on the basic power symbol. At a prime dividing $a'$ alone the signs are both reversed. For clarity, use a principal ideal generated by $\beta$ prime to $aa'$ and an $\ell$-th power locally at every place in $S$. Power reciprocity gives
$$
 (\alpha/(\beta))_\ell^c=
        \prod_{\mathfrak p\mid aa'}
                  (\beta/\mathfrak p)_\ell^{c v_{\mathfrak p}(\alpha)}
          =\theta((\beta)).
$$
This follows directly from the product formula for the Hilbert symbol and its tame formula, with the $S$-factors trivial. The second equality uses the cancellation on $S$-units. The residue of $\beta$ can be prescribed separately at any one prime of the symmetric difference by approximation. Squaring a nontrivial value preserves nontriviality since $\ell$ is odd.

This proves (11). The last argument explains why simply mixing all the available residue characters into one correlation need not give a power saving.

## 4. Uniform cancellation for nonzero $J$

We prove first that in **one** family the absolute value of
$$
 \sum_{(m,\psi_m),\,Nm\le X}
       \left(\prod_{\mathfrak p\mid m}z(\mathfrak p,\psi_{\mathfrak p})\right)
       \prod_{\mathfrak p\ne\mathfrak q\mid m}
                      \psi_{\mathfrak q}(\pi_{\mathfrak p})^J             \tag{12}
$$
is $\ll X/\log(2X)$ uniformly for $|z|\le1$. The second product here and below means both primes divide $m$, with both orders counted. Write $f(m)$ for the summand on labeled ideals. Then $f(ab)=f(a)f(b)C(a,b)$ for coprime factors and $|f|\le1$. No cancellation is assumed in $f$ on primes.

Choose a small $\delta>0$ depending only on the constants in (9)–(11), put $Z=X^\delta$, $Y_0=(\log X)^6$. We take $X$ sufficiently large. We will use that any fixed polynomial loss $Z^{O_{F,\ell,S}(1)}$ in the following applications of (9)–(11) is absorbed by the power saving. Bounds on the degrees are given below.

### 4.1. A medium prime divisor

For terms containing a prime of norm in $(Y_0,Z]$ sum over each such divisor $a$, dividing by the number of them. For $m=ab$ this divisor count is $1+\#\{\mathfrak p\mid b:Y_0<N\mathfrak p\le Z\}$ on the nonzero terms, independent of $a$. Thus on each dyadic range $M<Na\le2M$ and each of the finitely many $S$-unit parts in §3.2 the sum takes the form
$$
      \sum_{Nb\le X/M} B(b)\sum_{\substack{a\\Na\,Nb\le X}} A(a) C(a,b),
                     \qquad |A|,|B|\le1,                              \tag{13}
$$
with summations over labels. There are $O(M)$ choices of $a$. Apply Cauchy in $b$ and expand the square. The outer count is $O(X/M)$. Inside, the diagonal is $O(X)$ by (9), and the off-diagonal is at most $O(M^{2+2A} X^{1-\gamma})$ by (11) with $e=1$ and the smaller of the two cutoffs. In bounds such as this $A$ in an exponent denotes the constant in (10)–(11). Take $\delta$ so that the off-diagonal is $O(X^{1-\gamma/2})$. Thus (13) is $O(X/\sqrt M)$ and the dyadic sum is $O(X/\sqrt{Y_0})$.

### 4.2. A sieve for the complementary case

We give the extra argument that avoids a $\log\log X$ loss. For ideals with no medium prime write $m=ab$ uniquely with every prime of $a$ of norm $\le Y_0$ and every prime of $b$ of norm $>Z$. Those with $Na>Z$ contribute in absolute value at most
$$
 \ll X \sum_{\substack{Na>Z\\a\ {\rm smooth}}}\frac{v(a)}{Na}
 \le X Z^{-1/\log Y_0}
          \prod_{\substack{N\mathfrak p\le Y_0\\\mathfrak p\ {\rm split}}}
                       (1+ed/N\mathfrak p)
       \ll_B X(\log X)^{-B}
$$
for any fixed $B$, using (9) and the prime ideal Mertens bound. The $e$ in the product is the real exponential of 1.

For $Na\le Z$ use dyadic ranges $M\le Na<2M$, including $a=1$, and the same parts and formula (13), with $b$ now restricted to rough ideals. We require the following upper bound. There are real weights $\lambda_i$, supported on squarefree products of allowed primes with $Ni\le Z$, with $\lambda_1=1$, $|\lambda_i|\le1$, such that
$$
                 \sum_{i,j}\lambda_i\lambda_j g([i,j])
                                      \ll \frac1{\log Z}.               \tag{14}
$$
Here $[i,j]$ is the ideal lcm. In fact let $h_0$ be multiplicative on the support with $h_0(\mathfrak p)=g(\mathfrak p)/(1-g(\mathfrak p))=d/N\mathfrak p$. The sum $G_0=\sum_{Nu\le Z} h_0(u)\asymp\log Z$ follows from (9) by partial summation since $h_0(u)=v(u)/Nu$. Diagonalize the form as
$$
       \sum_u \frac1{h_0(u)}
                    \left(\sum_{i:\,u\mid i}\lambda_i g(i)\right)^2 .
$$
Take the inner sums equal to $\mu(u)h_0(u)/G_0$ on the support. Inversion gives $\lambda_1=1$ and
$$
 |\lambda_i|=\frac{h_0(i)}{g(i)G_0}
         \sum_{\substack{Nv\le Z/Ni\\(v,i)=1}}h_0(v)\le1,
$$
since $h_0(i)/g(i)=\sum_{j\mid i} h_0(j)$. The form is exactly $1/G_0$.

Consequently the count of labeled rough $b$ up to $T\asymp X/M$ is $\ll T/\log X$ by majorization with $(\sum_{i\mid b}\lambda_i)^2$ and (9). Apply Cauchy as before with this improved outer count. Majorize the **whole inner squared modulus** summed over rough $b$ by summing over all $b$ with this same nonnegative square weight. Expanding only after majorization, (9), (14) give $O(X/\log X)$ for the diagonal, and (11) gives a power saving off the diagonal. For clarity, the total errors from at most $O(Z^2)$ sieve pairs and $O(Z^2)$ pairs of small factors, with $N[i,j]\le Z^2$ and $Na,Na'\le Z$, are
$$
              O(Z^{4+4A} X^{1-\gamma}).
$$
Take $\delta<\gamma/(10+10A)$, also small enough for the rough count error relative to $X/Z$. This procedure uses no unproved estimate on correlations over primes or rough moduli. Each block of (13) is now $O(X/(\sqrt M\log X))$. Summing geometrically proves the assertion about (12).

### 4.3. Returning to all the labels

Separate the conductor into its $\kappa$ relatively prime parts for (7), chosen **after** specifying all the labels. The total number of choices with product norm $\le T$ is $\ll T(\log(2T))^{\kappa-1}$ by (9) and repeated partial summation. We may discard norms $\le\sqrt X$ in (12) with all families. Partition the rest by the index of a largest part, breaking ties by index. Its norm is $\ge X^{1/(2\kappa)}$. Fix the other parts with product norm $P$. The range for the selected part is an interval with endpoints at most $X/P$. All interactions with the fixed parts in (6) are products of permitted individual weights. Coprimality is imposed by zero weights. By the one-family estimate and subtraction at the endpoints this contributes $\ll X/(P\log X)$. The lower endpoint can include or exclude equality by using integer norms. Summing $1/P$ over the other labeled parts costs $O((\log X)^{\kappa-1})$ by (9). This proves Theorem B and (2) for $J\ne0\bmod\ell$, including the projection (4).

Over $\mathbb Q$, for example in the subfamily unramified at $\ell$ with local value there left free, take weight zero off the interval of primes $(X/2,X]$ and choose the phases at those primes to undo the individual Gauss contributions for the trivial $\pi$. Then all remaining nontrivial conductors are primes and each gives $\ell-1$ terms equal to one at $p\equiv1\bmod\ell$. The prime number theorem in progressions proves optimality of the uniform scale. Equation (3) follows by taking $\ell=5$, $n=1$, $h=(2,0)$ and inserting the indicated local restrictions and phases. Over $\mathbb Q$ the standard character root number is $\tau_m(\chi)/\sqrt m$ since all these characters are even. A change to the dual convention gives the same assertion by relabeling the characters.

## 5. Vanishing interaction and Jacobi characters

It remains to treat $J=0\bmod\ell$, with no arbitrary weights. In (6) the interaction and the factor involving $\eta_S$ disappear. The remaining product of Gauss sums at a prime is independent of the nontrivial additive character of its residue field, since changing the additive character scales the product by a character to the exponent $J$. Thus we may take the canonical trace character on each finite field.

We detail the global input and the possibility of cancellation by the determinant. Put $K=\mathbb Q(\mu_\ell)\subseteq L$. For the basic power character $\xi$ of a residue field at a prime of $K$ take the **modified** normalized Gauss sum $-g(\xi)$, with the minus sign. By Weil's Jacobi character theorem, in the formulation of Kubert–Lichtenbaum, [*Jacobi-sum Hecke characters and Gauss-sum identities*, §1, Proposition 1.2 and Theorem 1.5](https://www.numdam.org/article/CM_1983__48_1_55_0.pdf), the product
$$
                \prod_{j=1}^r(-g(\xi^{cj}))^{n h_j}                    \tag{15}
$$
gives a unitary Hecke character $\mathcal J_c$ of $K$. Indeed the integrality condition before the norm normalization is $\sum cjn h_j\equiv0\bmod\ell$. The normalized type, up to the common indexing by inverses or sign convention on embeddings, is
$$
 B(ac)=n\sum_{j=1}^r h_j\left(\left\{\frac{acj}{\ell}\right\}
                                  -\frac12\right),
           \qquad a\in\mathbb F_\ell^\times.                           \tag{16}
$$
Braces denote fractional part. This is the angular part in the sense of the centered algebraic exponents, so it changes sign under complex conjugation. For an extension of residue fields the modified Gauss sums lift by the exact residue degree power by Hasse–Davenport. The lifted character is the power character on that extension. Consequently the value at $\mathfrak P$ of $\mathcal J_c\circ N_{L/K}$ gives exactly (15) for the label determined by $\mathfrak P$ in (7), including when the residue field is not prime. Undoing the modified convention introduces the sign $\epsilon=(-1)^{nH}$ once per conductor prime.

For each term of the $S$-unit projector the Dirichlet series in $Nm$ is therefore
$$
  V(s)\prod_c L_L^S(s,\Theta_c)^\epsilon,\qquad
  \Theta_c=(\mathcal J_c\circ N_{L/K})\,\rho_u^c\,
                              (\omega^H\circ N_{L/F}),                 \tag{17}
$$
where $V$ is holomorphic and bounded on $\sigma\ge3/4$. As in (8) it suffices to compare the terms of degree one, with the same sign for every $c$. A finite number of primes over the excluded set can be omitted throughout. The determinant factor at a lifted prime of relative degree one is exactly the one in (6).

### 5.1. At least one factor has nontrivial angular part

The function $B$ on $\mathbb F_\ell^\times$ is odd and nonzero if $h\ne0$. Indeed the multiplicative Fourier coefficients of $\{a/\ell\}-1/2$ against **every odd** Dirichlet character modulo $\ell$ are nonzero by the formula for $L(0,\chi)$ and the functional equation with $L(1,\overline\chi)\ne0$. If $B=0$ it follows that $\sum_j h_j\chi(j)=0$ for every such character, up to replacing them all by their inverses. Extend $h_j$ to an odd function on the whole group. Its even coefficients vanish by oddness and all its odd coefficients vanish by these equations, forcing $h=0$.

Fix an embedding of $F$ and vary its extensions to $L$. On the $\ell$-th roots of unity they give a coset of $G$ in $\mathbb F_\ell^\times$. As $c$ ranges over the representatives in (7), the angular exponents (16) for all these extensions together see the entire function $B$. This is unchanged by a common inversion of the embedding index. The angular contribution of $\omega^H\circ N_{L/F}$ is the same at every extension of that fixed embedding, and independent of $c$. At a real base embedding it is zero. The finite order $\rho_u$ has no angular contribution. If all $\Theta_c$ had zero angular part, $B$ would be constant on the whole group, hence zero by oddness. Thus at least one factor cannot be a purely imaginary norm power. This also covers the case $d=1$, where all the different labels occur over one embedding.

### 5.2. Sharp partial sums of (17)

For completeness we state the standard analytic estimates used at this step. A fixed unitary Hecke character has a Hecke function with a pole only for a norm power, then a simple pole on $\Re s=1$. For fixed characters one has the classical Hecke zero-free region $1-c/\log(3+|\Im s|)$, with $c>0$ chosen small enough to exclude any fixed real exception and adjusted for fixed vertical shifts. There is no degree or conductor uniformity needed here. The inverse is polynomially bounded in a slightly narrower region, as is the Hecke function away from the poles. One can obtain the inverse bound by using the absolutely convergent Euler product at $1+1/\log(3+|t|)$ and integrating the logarithmic derivative over $O(1/\log(3+|t|))$. The local logarithmic derivative expansion over zeros of height within 1 gives $O(\log^2(3+|t|))$ in the narrower region at large height. For clarity, at a high zero $\beta+it$ of $L_L(s,\Theta)$ apply $3+4\cos x+\cos 2x\ge0$ to the Euler logarithmic derivatives of the zeta function, $\Theta$ at height $t$ and $\Theta^2$ at height $2t$, omitting the same finite set. The completed logarithmic derivative and Stirling give, for $1<\sigma\le2$,
$$
    0\le \frac3{\sigma-1}-\frac4{\sigma-\beta}
                       +O_\Theta(\log(3+|t|)).
$$
Here the other zero terms have nonpositive real part and poles at fixed heights in the last two terms contribute $O(1)$. Taking $\sigma=1+c_0/\log(3+|t|)$ with $c_0$ sufficiently small gives the asserted region at high zeros. On bounded intervals use Hecke nonvanishing on the line, with a possible pole separated. For the local zero count and expansion above, the real part at $2+it$ bounds the sum over zeros of $(1+(t-\Im\rho)^2)^{-1}$ by $O(\log(3+|t|))$. Subtracting the logarithmic derivative there controls the terms at distance greater than 1. This proves the needed polynomial bounds including for inverse factors.

All poles of (17) on $\Re s=1$ have order at most $\kappa-1$ by §5.1, and when $\epsilon=-1$ there are none. When $\kappa=1$ there are no poles in either case. Use a Mellin cutoff equal to one below $X$ and zero above $(1+\eta)X$ with $\eta=(\log X)^{-B}$, $B$ sufficiently large. Shift to a contour just inside the narrower region, leaving the finitely many poles to its right. The Mellin transform in the scaled variable is $\ll_j\eta^{-j}(1+|t|)^{-j}$ in this strip by integration by parts. Up to height $\exp(\sqrt{\log X})$ the contour shift saves $\exp(-c'\sqrt{\log X})$ up to a fixed power of $\log X$, taking $j$ greater than the polynomial growth exponent plus two. The higher tail has the same quality by Mellin decay. Every residue is $O(X(\log X)^{\kappa-2})$ because the Mellin transform and its finitely many derivatives at fixed pole positions remain bounded as $\eta\to0$.

To remove the cutoff, the number of all labels up to $Y$ is $Y P_{\kappa-1}(\log Y)+O(Y^{1-\gamma'})$ for a fixed polynomial and $\gamma'>0$. This follows by the proof of (9) using the product $\zeta_L(s)^\kappa$ times the absolute correction for the unprojected label count and retaining the full residue. In particular the boundary costs $O(\eta X(\log X)^{\kappa-1}+X^{1-\gamma'})$. This proves (2) also when $J=0$. The equidistribution assertion follows by the character criterion on a compact torus.

## 6. Boundaries of the result

The two mechanisms have different strengths. With nonzero $J$ the interaction between coprime conductors gives cancellation even when every individual local phase is changed. With zero $J$ one uses the actual archimedean types of Jacobi characters and the full range of residue-character orbits. Neither estimate gives control over the mixed nonzero trace and determinant frequencies of higher symmetric powers. Nor does a conjugation-invariant distribution of root numbers provide the analytic continuation required by a converse theorem.
