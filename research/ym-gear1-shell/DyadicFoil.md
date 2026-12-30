# The signed replica estimate XVII. A positive dyadic foil with the exact first winding coefficient and no uncancelled poles on any fixed outer collar

The reason for coprimality in XV or a second count in XVI is substantive. Here is an obstruction at the level of scalar partition functions. It retains the real dyadic quadratic estimates together with positive finite-volume moment generating functions. It has no lattice gauge or common multi-axis transfer realization asserted. It gives **no counterexample for Wilson theory**.

## 1. Result

For all sufficiently large \(n=2^k\) in one dyadic sequence we construct even moment generating functions \(Z_n\) of probabilities supported on \([-6n^4,6n^4]\). Write
\[
 P_n=n^{-4}\log Z_n,\quad Y_n=P_n-P_{2n},\qquad
 H_n=16 n^4Y_n,\qquad D^*_{2n}=H_n/2 .
\]
The last object is a scalar surrogate only. The following all hold.

1. For all real b, \(0\le H_n\le2,\ H_{2n}\le 8 H_n^2\). Thus \(D^*_{4n}\le16(D^*_{2n})^2,\ D^*_{2n}\le8n^4Y_n,\ n^4Y_n\le2(D^*_n)^2\) when defined. Compare III.
2. The exact first pressure difference coefficient of 4D SU(2) in XII holds,
\[
                 Y_n(z)=\frac{12}{n}(z/4)^{4n}+O_n(z^{4n+1}).                  \tag{1}
\]
3. On real compact sets avoiding \(\pm 8\), \(H_n\) decays exponentially in n. Yet \(H_n(8)\ge\log 2\) for **every** side. The limiting pressure is \(C^\infty\) on the whole real line.
4. In the closed unit neighborhood of \([0,8]\) all poles of \(Y'_n\) approach 8. On any fixed compact subset there omitting 8 the number of **distinct zeros of each individual partition function** is even bounded independently of n. The multiplicity count on some such compacts is of volume order. This distinction permits the example.

A common factor per unit volume can match any prescribed fixed finite number of Wilson coefficients as detailed separately. We first give a construction without that adjustment.

## 2. Scales

Let \(m=m_k\ge128\) be powers of two, with \(m_{k+1}=m_k\) or \(2m_k\), \(m_k=O(k^C)\) for a fixed C, and
\[
                 \sum_{k\ge256}\frac1{k m_k}=\infty .
\]
A doubling of m is called a jump. For example m can be fixed, or the power of two rounded up from \(128\log k\). Starting at \(k=256,\ \rho=1/64\), keep \(\rho_{k+1}=\rho_k\) on jumps and otherwise use
\[
            \rho_{k+1}=(k/(k+1))^{1/m}\rho_k .
\]
Here and below \(\rho=\rho_k\). Then \(\rho\to0\), \(1/\rho=O(k^{1/128})\), and \(\rho\le C_1 k^{-1/m_k}\). Indeed the sum of \(1/(km_k)\) over jumps is finite by geometric growth of m there. Use \(1/m_i\ge1/m_k\) for earlier indices in the ordinary terms of \(-\log\rho_k\), subtracting at most a bounded correction for the skipped terms. In particular
\[
                 (8k)^{1/(2m_k)}\rho_k\longrightarrow0 .                       \tag{2}
\]
Start the actual partitions at \(k_0\) as large as needed. Put
\[
 a=(\log2)/8,\quad x=e^{az},\quad w=(x-2)/(x-1),\quad
 Q_k(x)=(x-2)^{2m}+\rho^{2m}(x-1)^{2m},\quad
 y=(\rho/w)^{2m},\quad u=y/(1+y),\quad g=1-(1+y)^{-k}.
\]
All expressions are rational in x with the evident continuations. On the real line \(0\le u\le g\le1\). Let \(p=2n/m\), a large even integer, \(T=kp\). Set
\[
 t=
 \begin{cases}
 (1-(k/(k+1))^2)u &\text{ordinary step},\\
 4u^2(1-u)^2&\text{jump},
 \end{cases}\qquad
 S_T(t)=(1-t)^{2T}\sum_{i=0}^{T-1}\binom{2T-1+i}i t^i .
\]
Use the two factors
\[
          R_k(x)=(1-g^p/2)S_T(t),\qquad
          C_n(z)=1-\epsilon_n\tanh^{4n}(z/2).
\]
The desired recurrence is
\[
 Z_{2n}=Z_n^{16}R_k(x)R_k(x^{-1})C_n(z).                                      \tag{3}
\]
The rational quotients here will be cleared **exactly** inside the positive partition functions.

## 3. The real comparison and the coefficient

On the real axis \(0\le t\le1/4,\ t\le u\), using \(4u(1-u)^2\le16/27\). The binomial identity
\[
  S_T(t)=\sum_{i=0}^{T-1}\binom{3T-1}i t^i(1-t)^{3T-1-i}
\]
follows by differentiation and the value at zero. The complementary tail is bounded by both \((8t)^T\) and \((.95)^T\). For the latter weight the tail by \((3/2)^{i-T}\), giving \((2/3)^T(9/8)^{3T-1}\). Thus \(1-S_T\le(8(.95)^{k-1}g)^p\), and
\[
       \tfrac12 g^p\le -\log R_k\le1.01 g^p.                                  \tag{4}
\]

At the same positive x let \(g',p'\) denote next-scale values. We claim
\[
                         (g')^{p'}\le (4/3)^2 g^{2p}.                          \tag{5}
\]
For \(y\ge1-4/k\), \(g\ge1-9/n\), using \((1-2/k)^k>1/9\) for \(k\ge256\), so \(g^p\ge1-18/m>3/4\). In the remaining range, on an ordinary step \(y'=(k/(k+1))^2 y,\ p'=2p\). The function \(s\log(1+y k^2/s^2)\) decreases for \(s\ge k\) since \(\log(1+v)\le2v/(1+v)\) for \(0\le v\le1\). This gives \(g'\le g\). On a jump \(y'=y^2,\ p'=p\). Now \(g'\le g^2\). Indeed, at \(y\le4/k\) use \(g'\le(k+1)y^2,\ g\ge ky/(1+ky)\). Otherwise
\[
        k\log((1+y)/(1+y^2))\ge k y(1-y)/2>\log4,
\]
which gives \((1+y^2)^{-k-1}\ge2(1+y)^{-k}\). This proves (5) and, by (4), each negative logarithm of R has next value at most eight times its square.

The coefficient of \(z^{4n}\) in the two negative log R terms is
\(b_n=(k\rho^{2m})^p a^{4n}\), since \(Q_k(1)=1,\ g\) begins at order \(2m\), and the complementary tail of S begins at order at least \(2mT\). There are no lower terms. Take
\[
                 \epsilon_n=2^{4n}(192n^3\,4^{-4n}-b_n).
\]
By (2) and \(a<1/4\), \(96n^3 2^{-4n}\le\epsilon_n\le192n^3 2^{-4n}\) eventually. This gives (1), \(0<\epsilon_n<1/100\) and \(\epsilon_{2n}\le\epsilon_n^2\). Thus the negative log C term has the same quadratic inequality. Summing the three nonnegative terms proves the recurrence for H. Its upper bound 2 follows from \(-\log(1-g^p/2)\le\log2\) and the tail and correction bounds. At \(x=2,\ g=1\). On a compact real set away from 8 we have \(g\le k(\rho/|w|)^{2m}\), giving exponential decay of \(g^p\) by (2). Use the reflected statement for the other R.

## 4. Clearing the denominators at the next scale

Write \(d=1\) ordinarily and \(d=4\) on a jump. The denominator \(Q_k^{h_k}\), \(h_k=T+d(3T-1)\le13T\), clears \(R_k\). Write \(W_k=Q_k^{h_k} R_k\), a positive polynomial on the real x axis of degree \(2m h_k\) by the nonzero leading limit of R. Then
\[
                              Q_{k+1}^{2T}\mid W_k .                           \tag{6}
\]
Indeed \(1-t=Q_{k+1}/Q_k\) ordinarily. At a jump
\[
              1-t=\frac{(1+y^2)(1+4y+y^2)}{(1+y)^4},
\]
with the first numerator giving \(Q_{k+1}\) after homogenizing. Use the explicit factor \((1-t)^{2T}\) in S. Since \(p'\le2p\),
\[
                        h_{k+1}\le26(k+1)p<32T.
\]
Thus sixteen copies of the new factor cover the next denominator, even with strictly positive multiplicity left over.

We need the roots of \(Q_k,W_k\). For all sufficiently large k each satisfies
\[
   \frac1{8k}\le|y|\le128,\qquad
   |\arg y|\ge \frac1{256k},\qquad
   |x-2|=o(1),\qquad
   |\operatorname{Im}x|\ge\frac{\rho}{4096\,k m}.                              \tag{7}
\]
Here and below angles use the principal branch. The points \(x=1,2\) are excluded by positivity. For Q take \(y=-1\). For \(g^p=2\), \(|y|<1/(8k)\) would imply \(|g|\le1/7\) by the power series, and \(|y|\ge4\) gives \(|1-g|\le3^{-k}<2^{1/p}-1\). In the indicated excluded angular sector \((1+y)^{-k}\) has modulus at most one and argument of absolute value below \(1/256\), hence \(|g|\le1\).

For the S roots, if t is at distance at most .001 from \([0,1/4]\), the complex complementary tail has absolute value at most
\((2/3)^T(9/8+.0025)^{3T-1}<1\) by the same weighting. If \(|y|\le1/128\) or \(|y|\ge128\), the jump expression is within .001 of zero. The ordinary expression is within .001 of zero or of \(1-(k/(k+1))^2\), respectively. In the sector \(|\arg y|\le1/(256k)\) move to the positive axis at constant modulus. There \(|u|,|1-u|\le1\) throughout the arc and \(|du/d\arg y|\le1\), so the change in t is at most \(24/(256k)<.001\). This proves the first two bounds in (7).

Now \(\rho/2\le|w|\le (8k)^{1/(2m)}\rho=o(1)\). The angle from the real w axis is at least \(1/(512km)\) by the power \(2m\). Use \(x=(2-w)/(1-w)\) and \(|\operatorname{Im}x|=|x-1|^2|\operatorname{Im}w|\) to finish (7).

## 5. Positivity of the individual measures

For a real quadratic \((x-u_0)^2+v^2\) with \(|u_0+iv|\le3,\ v\ne0\), multiplication by \((1+x)^K\) gives nonnegative coefficients if \(K\ge256/v^2\). To check this put \(L=K+2\). The coefficient at i times \(L(L-1)/\binom Li\) is
\[
 (i-u_0(L-i))^2+v^2(L-i)^2-i-(u_0^2+v^2)(L-i).
\]
The first two terms together are at least \(v^2L^2/16\) by minimizing in \(i/L\), so the test suffices. We will use this for each conjugate pair, permitting different factors to use separate copies of \(1+x\).

With \(n_0=2^{k_0}\), start
\[
     A_{n_0}(x)=(1+x)^{n_0^4}Q_{k_0}(x)^{h_{k_0}},\qquad
     A_{2n}=A_n^{16} R_k(x).
\]
By (6) these are polynomials with the original factors \(1+x\) to power \(n^4\) available. Other roots are inherited with at most the sum of their multiplicities before division, taking the sixteenth power into account. By (7) each new conjugate pair at k requires at most
\[
               K_k=\left\lceil 2^{32}(k m_k/\rho_k)^2\right\rceil
\]
copies of \(1+x\). Per unit volume the total required, even ignoring future removals, is at most
\[
     \frac{26 k_0 n_0 K_{k_0}}{n_0^4}
             +\sum_{k\ge k_0}\frac{26 k\,2^k K_k}{(2^{k+1})^4} .
\]
Indeed \(m h_k\le26kn\). This bound is less than one for large \(k_0\), since K grows at most polynomially in k. Thus **each** \(A_n\) has nonnegative coefficients. Its degree divided by \(n^4\) is constant and at most two by increasing \(k_0\) if needed.

Independently start \(B_{n_0}=\cosh(z/2)^{n_0^4}\) and set \(B_{2n}=B_n^{16}C_n(z)\). Each replacement consumes \(4n\) cosh factors, changing their product to
\(\cosh^{4n}(z/2)-\epsilon_n\sinh^{4n}(z/2)\), with nonnegative exponential coefficients. The total consumption per unit volume is at most \(\sum_{k\ge k_0}4n/(2n)^4<1\). Now use
\[
                    Z_n(z)=B_n(z)A_n(x)A_n(1/x)/A_n(1)^2 .
\]
These even entire functions are moment generating functions with support radius at most \((1/2+2a)n^4\), and satisfy (3) exactly.

## 6. Outer collars and real smoothness

The correction C has neither zeros nor poles for \(|\operatorname{Im}z|<\pi/2\), by the modulus of tanh. In the unit neighborhood of \([0,8]\), (2) and (7) put all possible new zeros and poles of the ratio in (3) uniformly close to 8 for large k. The reflected locations near \(-8\) and the other exponential periods are outside this neighborhood. On any compact subset omitting 8 only finitely many steps can add new locations. But for every sufficiently late ordinary factor \(Q_{k+1}\) all its roots persist after the next denominator removal with positive multiplicities, thereafter multiplied by 16 at each later step at least for the reserved copies. More explicitly factor \(Q_{k+1}^{2T}\) out of \(W_k\), pay the next denominator from its sixteenth power alone and keep the remainder. At every subsequent scale pay from the newest factor. Hence on compact sets containing one such root the eventual count with multiplicity is at least a fixed positive constant times \(n^4\). Such fixed roots approach 8 in the z variable as the creation step increases. The same argument applies at jumps.

Finally \(Y_n\) is \(O(n^{-4})\) on the real line. For any fixed positive derivative order j, the log derivatives of each real-axis factor \(e^{az}-\zeta\) or \(e^{-az}-\zeta\) with roots as in (7) cost \(O_j((k m/\rho)^j)\) on real compact sets by the chain rule. There are \(O(k n)\) factors counted with multiplicity in the two rational functions. The correction log has uniformly bounded fixed derivatives, using a smaller fixed strip and \(\epsilon_n<1/100\). Thus the series of j-th derivatives of the pressure differences converges locally uniformly, proving smoothness.

The script checks both denominator substitutions, binomial identities and the scalar estimates. Small polynomial instances check identities only. No zeros of an actual Wilson integral are used.
