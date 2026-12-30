# A fixed spatial cross-section defeats uniform replica and neutral gap bounds

30 December 2026 · w-4e1a · Two growing strengths, no prescribed links

## 1. Result on a time-like line of fixed width

Use the periodic Wilson action of [the positive sheet](positive-sheet.md), with product Haar on **every** link. All short and long traces use the identical profile, with $Z_0$ the true center projection. Put
\[
        W=2^{44},\qquad b\ge2^{32768},\qquad
        L=2^j,\quad j\ge50,\qquad L\le e^{4b}.
\]
In particular $L\ge64W$. The large width is a constant independent of $b,L$.

**Theorem 10.** There is a fixed set of exceptional faces, periodic of period 32 in time and with all its vertices strictly inside
\[
                 (0,16)\times(0,16)\times(0,32W)
\]
in space. Give them a common strength $h$ and all other faces strength $b$. Some
\[
                    2^{-24}\log b\le h\le 2^{26}\log b
\]
has all of the following properties. Write $T$ for the largest power of two at most $e^{32b}$, and $c_b=2-48e^{-b/2^{37}}$.

* At every time length $m$ divisible by 32 with $1\le m\le T/2$,
\[
         \frac{Z(m)^2}{Z(2m)}\ge c_b,\qquad
         \frac{Z_0(m)^2}{Z_0(2m)}\ge c_b . \tag{55}
\]
In particular the ordinary half-time excess at $m=L/2$ and the center-projected excess at $m=2L$ both exceed $0.34$.
* For the 32-step physical transfer in the center-invariant sector, let $\rho_0,\rho_1$ be the two largest eigenvalues counted with multiplicity. Then
\[
       \gamma_0=\frac1{32}\log(\rho_0/\rho_1)
               \ \le\ 2048 b L^3 e^{-32b}. \tag{56}
\]
* Use the same exceptional set on $\mathbb Z^4$ without spatial copies. For every $1\le n\le L/2$ the normalized site-Hamming coefficient with the strength supremum restricted to translates of this one profile satisfies
\[
                       Q_n\ge 1-n^4 e^{-32b}. \tag{57}
\]
Each translate has at most $6\cdot16^2\cdot32W(n+2)$ exceptional incident faces. This estimate rules out a fixed margin below one. It allows a strict contraction with an extremely small margin.

The number of changed faces at the physical time lengths is $O(L)$, a fraction $O(L^{-3})$. In the scaling $a=r_*/L$, $b/\log(a^{-1})\to11/(3\pi^2)$ we have $\log L/b\to3\pi^2/11<4$. Thus on this dyadic sequence the minimum coupling goes to infinity, the exceptional spatial diameter in physical units goes to zero and $\gamma_0/a\le 2048 b e^{-16b}/r_*\to0$. This obstructs uniformity even along one scalar weakening of a specified set. The profile **breaks spatial translation invariance**. Neither a gap estimate nor a replica inequality for the homogeneous periodic law is contradicted.

## 2. Opening the sheet in the third spatial direction

Take the construction of [Theorem 9](binary-sheet.md) but use only $W$ tiles in $z$. Their centers are $8W+8+16i$ for $0\le i<W$. Start with the first tile in its original orientation and reflect successively as before. In $t$ keep the periodic array with centers $8+16r$. There are $K=T/16$ time rows, with $K\ge W$, and $M=WK$ tiles. Retain the two half-tubes out to the outermost $z$ walls $8W,24W$, with no continuation beyond. Define the neighbors after this truncation. The caps and all neighbors have strength $h$. The 203 other selected faces per tile have strength $b$. The supports obey the strict bounds above, including for neighbors of the end rings.

The definitions of main defect $E_v$, cap sign $\sigma_v$, good tile and precise core are unchanged. Adjacent good tiles agree. In the comparison with neighbors switched off, integrating a dangling half-tube, including its far end ring, gives a constant independent of the core. Indeed formula (3) integrated in the second holonomy gives the integral of the convolution, independent of the first. The free rim has Haar holonomy and no other selected incident face outside that tube. Consequently the core sign flip and auxiliary comparison in (51)–(54) are still available. No symmetry in $z$ of the truncated interacting array is needed.

## 3. A probability estimate without periodicity across the width

First use the **homogeneous** ordinary torus at time $T$. Delete every face strictly inside the spatial box of §1 and write $Z_{\rm del}$ for the result. As in (48) the ratio to the homogeneous partition function is the expectation of the exponential of the deleted costs. Replicate this function by reflections across spatial boxes of sides $16,16,32W$ in the three directions. Each side count is a power of two and at least two. The copies cancel disjoint sets of faces. Repeated Cauchy–Schwarz and the homogeneous all-link cap bound give
\[
 \log(Z_{\rm del}/Z_b)
 \le \frac{128 L^3T\log b}{(L/16)^2(L/(32W))}
 =2^{24} M\log b . \tag{58}
\]
All modified ordinary partition functions with $0\le h\le b$ are at least $Z_b$.

We now use only time reflections of the **modified** measure. For a set of marked tiles let $S_r$ be its set of spatial indices in time row $r$. For a fixed nonempty set $A$ of these indices, the probability of $E_{(i,r)}>a$ for all $i\in A$ in **every** row is bounded by
\[
         \exp\big[K(2^{24} W\log b-ba|A|)\big] .
\]
Indeed the numerator is bounded by $Z_{\rm del} e^{-baK|A|}$, and (58) applies. Set $\phi(\varnothing)=1$ and
$\phi(A)=\min(1,\exp(2^{24} W\log b-ba|A|))$ for the other sets. Then
\[
          \Pr_h(E_{(i,r)}>a\text{ for all }i\in S_r,\ 0\le r<K)
               \ \le\ \prod_r\phi(S_r). \tag{59}
\]
To see this, divide by the product on the right and maximize over the finite set of row words. Given the tangential links on two opposite time walls, the two halves are independent reflections. This holds also at the two open spatial ends. The two reflected words obtained by retaining one half at a time have products whose geometric mean is the original product. Cauchy–Schwarz thus forces both reflected words of a maximizer to maximize. Double a constant run of rows successively until the whole word is constant, using the dyadic length. A maximum above one would contradict the preceding estimate for that constant word.

Because $W$ is fixed,
\[
         2^{24}W\log b\le
             \min(b/2^{33},b^{1/4}/2^{13}).
\]
For $a=2^{-32}$ equation (59) bounds the probability of any prescribed set of bad tiles by $q$ to the number of tiles, with $q=e^{-b/2^{33}}$. Taking $a=2^{-12}b^{-3/4}$ shows that a fixed core fails precision with probability at most $w=e^{-b^{1/4}/2^{13}}$.

## 4. Controlling a long cylinder and calibrating its strength

Let $u=e^{-b/2^{37}}$, so $q=u^{16}$. For any two prescribed tiles the probability of disagreement is less than $u$. To prove this discard the time wrap and count cuts in the open $W\times K$ grid. As in §3 of the positive sheet a disagreement component of $s$ edges costs at most $4^s q^{s/4}$, with at most $324^{s-1}$ traversals from a fixed initial edge. If $s<W/2$, neither projection of its coordinate box can fill a side. For a component separating the prescribed pair the connected exterior argument gives at most $648s^4$ initial edges. For all $s\ge W/2$ use at most $2WK$ initial edges. Summing gives the upper bound
\[
    \frac{648\cdot4 u^4}{1-16\cdot324\cdot4u^4}
        +4WK e^{-bW/2^{37}} < u .
\]
In the tail we used $1296 e^{-b/2^{35}}\le e^{-b/2^{36}}$. The exponent $bW/2^{37}=128b$ pays for $K\le e^{32b}$ with room to spare. This is where the fixed transverse width is used to reach the physical time scale.

At $h_-=2^{-24}\log b$, the precise-core comparison of §4 of Theorem 9 now gives
\[
               \Pr_{h_-}(\sigma_v=+1)\le b^{-M/16}+512(w+u).
\]
Only the two dangling ends differ, and their factors were accounted for in §2. At $h_+=2^{26}\log b$, if at least half of all cap signs are negative their total cost is at least $h_+M/2$. Hence by (58) that event has probability at most $b^{-2^{24}M}$. For a fixed tile the expected fraction disagreeing with it is less than $u$. Markov's inequality therefore gives
\[
               \Pr_{h_+}(\sigma_v=-1)\le b^{-2^{24}M}+2u.
\]

Use as $f_0,f_{T/2}$ the signs of the spatial $xy$ ring at $x=y=8$ and $z=8W+8$ on the two cuts. They are invariant under all spatial center actions. Either terminal sign differs from its adjacent cap sign only on a bad tile. Thus the ordinary wrong-sign probabilities at the two endpoint strengths are below $1/16$ and the ordinary disagreement probability of the two cuts is at most $2q+u$. The center projection comparison (17) multiplies these upper bounds by at most eight. Continuity supplies a common $h$ at which the projected mean of $f_0$ is zero. At that point the correlation of $f_0,f_{T/2}$ in the projected measure is at least $1-48u$. Here and below the time seam can be moved for these invariant tests.

## 5. Shorter times and the physical transfer

Let $R$ be the 32-step transfer from time zero with half the spatial weight at each end and all time links integrated. It is positive semidefinite and trace class by reflection at time 16. Its kernel is strictly positive. The center projection $P$ commutes with $R$ and all the sign tests. These facts, including the identification of the twisted integrals with projected traces, follow by the gluing argument of §4 of the positive sheet. Put $p=T/64$ and $A=PR^p$. The two sign compressions used there give
\[
                      (\operatorname{Tr} A)^2/\operatorname{Tr}(A^2)\ge c_b.
\]

For $m=32j'$ with $1\le j'\le p$, the purity of $PR^{j'}$ is at most that of $PR^p$ by convexity of the log power sum. The same upper bound $1/c_b$ holds for the purity of the full $R^{j'}$. Indeed if this latter purity exceeds $1/2$, deleting the non-invariant eigenvalues cannot decrease it, as a nonnegative top eigenfunction averages to a nonzero center-invariant one. The elementary deletion inequality is proved in §4 of the positive sheet. In the complementary case the upper bound is immediate. These comparisons prove (55) with one calibration for every shorter time listed.

For the spectrum in the invariant sector let $r_i=\rho_i/\rho_0$. The projected ratio at $T/2$ gives
\[
         \sum_{i\ge1}r_i^p\ \ge\ \sqrt{c_b}-1>1/4 .
\]
In particular $\rho_1>0$. The trace of $R$ is at most one because all plaquette weights are at most one. The ordinary integral at time $32a$ for $a$ a positive integer is at least $e^{-384baL^3}$ since there are $6\cdot32aL^3$ faces with cost at most $2b$ each. Taking roots of the trace of $R^a$ shows that $\rho_0\ge e^{-384b L^3}$, using the equality of the full and invariant top eigenvalues. Thus
\[
     \frac14<\sum_{i\ge1}r_i^p
       \le r_1^{p-1} \operatorname{Tr}R/\rho_0,\qquad
     \gamma_0\le\frac{384b L^3+\log4}{T/2-32}
             \le\frac{1024 b L^3}{T}.
\]
As $T>e^{32b}/2$, this proves (56). The nonzero spectrum is physical because integrating the temporal links implements the vertex gauge projection at the endpoints. The time in this bound is Euclidean transfer time, independent of any sampling dynamics.

## 6. A finite-side consequence for block contraction

Work at this same $h$, now under the ordinary law of time $T$. The projected sign probabilities on the first cut are $1/2$ each. By (17) both ordinary probabilities are at least $1/16$. Thus $\operatorname{Var}(f_0)\ge15/64$. For any cap sign $\sigma_v$ the ordinary disagreement with $f_0$ costs at most $q+u$, so
\[
           \operatorname{Cov}(f_0,\sigma_v)
              \ \ge\ 15/64-4(q+u)>1/5 .
\]
Indeed replacing one copy of $f_0$ in its variance changes the product mean and the product of the means each by at most $2(q+u)$.

For $n\le L/2$ a local block with its interaction collar on the torus sees a translate of the stated infinite assignment. All exceptional spatial bases in $z$ lie between $8W-1$ and $24W+1$, leaving a separation greater than $n+2$ between successive copies. The $x,y$ separations are larger still and the time array is periodic. Use the ordinary uniform block resampling operator and $F=\frac12\sum_v\sigma_v$. The cap supports are site-disjoint, so $F$ is 1-Lipschitz. If $Q_n<1$, the resampling covariance estimate in §5 of the positive sheet, with $g=f_0$ supported on at most four sites, yields
\[
               M/10 < \operatorname{Cov}(f_0,F)
                          \le 4 n^4/(1-Q_n).
\]
The argument works with the uncentered $g$, since the uniform limit of the iterates of $F$ is subtracted in the telescoping sum. Consequently $1-Q_n<640 n^4/(WT)<n^4 e^{-32b}$. For $Q_n\ge1$ the claimed inequality holds directly.

In particular a uniform contraction criterion with threshold $1/2$ fails throughout this range. Even a positive rate inferred from $\log(1/Q_n)$ in this range would satisfy $\log(1/Q_n)\le 2e^{-16b}$, too small to certify a physical rate by division by any block side in lattice units and conversion by $1/a$. The obstruction concerns robustness to the specified line of weakened faces. It leaves the normalized block question at strictly homogeneous strength open.

## 7. Intensive free energy and the spatial location of the defect

For a time length $m$ divisible by 32 let $N_m$ count modified faces. Then $N_m\le 6\cdot 16^2\cdot32W m$. The common weakening from $b$ to $h$ changes the logarithm of the Boltzmann weight by a number between zero and $2b N_m$, also in each twisted integral. Thus the log partition functions of either type change by at most $2b N_m$. The relative entropy in either direction between the corresponding normalized laws is bounded by $2b N_m$ as well, since the log likelihood ratio is bounded in absolute value by that number. For the projected law include the twist as a discrete coordinate. Dividing by $L^3m$ makes all these bounds $O(b/L^3)$, tending to zero on the physical sequence. Summing the action over all sites and controlling only the intensive error at that scale does not yield the required uniform order-one bound on the replica difference.

With a fixed time period, any profile that changes even one face of each period changes at least $m/32$ faces over time $m$. The linear order here is therefore minimal within this class of repeated interventions. This is a counting observation, with no optimality claim about the width or about profiles without a fixed period.

**Checks.** The [finite-width checker](verify_line.py) constructs the truncated ends on reduced arrays, tests the time reflection and the failure of spatial continuation, exhausts small row words in the dissemination step and verifies the scale and spectral constants. The full width and time ranges are handled by the estimates above.
