# Primitive abc triples forced by an eleven-colour obstruction

Let the nonzero integers $a_1,a_2,a_3$ have greatest common divisor one and no nonempty subset with sum zero. Suppose every eleven-colouring of the positive integers has a monochromatic solution of $\sum_i a_i x_i=0$. Write $H=\max_i |a_i|$. For each pair $i<j$, set

$$
g_{ij}=\gcd(|a_i|,|a_j|),\quad X_{ij}=a_i/g_{ij},\quad
Y_{ij}=a_j/g_{ij},\quad W_{ij}=X_{ij}+Y_{ij}.
$$

The integers $X_{ij},Y_{ij},W_{ij}$ are nonzero and pairwise coprime. Rearranging their absolute values gives a primitive positive sum $x+y=z$ with height $K_{ij}=\max(|X_{ij}|,|Y_{ij}|,|W_{ij}|)$. Let $r_{ij}=\operatorname{rad}(|X_{ij}Y_{ij}W_{ij}|)$, the product of its distinct prime factors.

**Theorem.** At least one of the three pairs satisfies

$$
  H r_{ij}^{72}\le 2^{9500} K_{ij}^{72},
  \qquad
  r_{ij}^{72}\le 2^{9501}K_{ij}^{71}.
$$

The inequalities are unconditional. For $H\le 2^{64}$ they hold for every pair, as $r_{ij}\le K_{ij}^3$ and $K_{ij}\le 2H$. The usual abc conjecture with any exponent below $72/71$ would leave only finitely many primitive coefficient triples in the hypothesis. This conclusion depends on the unknown abc constant and leaves the exceptional triples to be determined.

## Integer divisibility

Put $Z=|a_1a_2a_3|$, $D=\prod_{i<j}|a_i+a_j|$, $T=|a_1+a_2+a_3|$, $U=\prod_{i<j} g_{ij}$, and $Q=\operatorname{rad}(ZD)$. We claim that

$$
                 U^{12}Q^{36}Z^{190}\mid D^{147}T^{157}.       \tag{1}
$$

Let $p$ be prime. If $p\nmid Z$, the valuation of the left side is either zero or $36$. In the second case $p\mid D$. Suppose now that $p\mid Z$. Primitivity ensures a coefficient has valuation zero. We use the three local colouring theorems for distinct valuations, two equal positive valuations, and one positive valuation. [Formal proofs](../../TruthMines/RadoBoundedness/PadicColoring.lean)

* If $p$ divides two coefficients, they have equal valuation $d>0$, since three different valuations give an avoiding four-colouring. Their sum has valuation $s$ with $3s>8d$, since $3s\le8d$ gives an avoiding eleven-colouring. The other two pair sums and the total sum have valuation zero. Thus the difference between the right and left valuations in (1) is $147s-392d-36=49(3s-8d)-36\ge0$.
* If $p$ divides exactly one coefficient to exponent $d>0$, let $s$ be the valuation of the sum of the other two. When $s<d$, the one-positive-valuation theorem implies $8s>5d$. When $s\ge d$, this inequality holds directly. The total sum has valuation $h\ge\min(s,d)$, so also $8h>5d$. Hence $147s+157h\ge304\min(s,h)\ge190d+38$, which exceeds the left valuation $190d+36$.

This proves (1). In particular $U^{24}Q^{72}Z^{380}\le D^{294}T^{314}$.

## Archimedean estimate

If all coefficients have the same sign, there are no positive solutions. After a permutation and an overall change of sign we may therefore write the equation as $ux+vy=cz$ with $u,v,c>0$. Both $u/c$ and $v/c$ differ from one. We prove

$$
                 H D^{270}T^{314}\le 2^{9500}Z^{380}.          \tag{2}
$$

For $t>0$, set $R(t)=\max(t^{-1/8},t^{1/3})$ and $S(t)=\max(t^{-1/2},t)$. Interchange the two positive coefficients, if necessary, to put $t=u/c,\ w=v/c$ in the order $R(t)\ge R(w)$. Let $R=R(t)$ and $S=S(w)$. Both exceed one, and $S^2\le R(w)^8\le R^8$.

Colour a positive integer $n$ using $j=\lfloor\log_R n\rfloor$ and $i=\lfloor\log_S n\rfloor$. Take the unique integer $k\in[j,j+2]$ congruent to $i$ modulo three, and use $k\bmod 11$ as the colour. For two arguments of the same colour whose coarse index difference is in $[0,8]$, the lifted indices differ by an integer in $[-2,10]$ divisible by eleven. They are therefore equal, the coarse difference is at most two, and the fine indices agree modulo three. Thus a ratio of the larger argument to the smaller in $[R^3,R^8]$ is forbidden. A ratio in $[S,S^2]$ is also forbidden, since $S^2\le R^8$ and the fine index difference is then either one or two.

By hypothesis this colouring admits a monochromatic solution. If $t<1$, then $x/z<1/t=R^8$, hence $x/z<R^3$. If $t>1$, then $z/x>t=R^3$, hence $z/x>R^8$. Both cases give $tx/z<R^{-5}$. If $w<1$, then $y/z<1/w=S^2$, hence $y/z<S$. If $w>1$, then $z/y>w=S$, hence $z/y>S^2$. Both give $wy/z<S^{-1}$, so

$$
                         1<R^{-5}+S^{-1}.                      \tag{3}
$$

Write $B=Z^{190}/(D^{135}T^{157})$. It suffices to prove $B\ge2^{-4750}\sqrt H$. Three ranges cover every coefficient ratio.

1. **$R\le2$.** Both $t,w$ lie in $[2^{-8},8]$. Thus $H\le8c$ and all coefficients have magnitude at least $2^{-11}H$. One has magnitude $H$, so $Z\ge2^{-22}H^3$. Together with $D\le(2H)^3$ and $T\le2H$, this gives $B\ge2^{-4742}H^8$.
2. **$R>2,\ t<1$.** Let $\epsilon=R^{-5}=(u/c)^{5/8}<1/32$. From (3), $S<(1-\epsilon)^{-1}$, so $(1-\epsilon)^2<w<(1-\epsilon)^{-1}$. Hence $c/2<v<2c$ and $|v-c|<2c\epsilon$. Here $u<c\epsilon$, $H\le2c$, $Z\ge uc^2/2$, and

   $$
   D=(u+v)|u-c||v-c|\le6c^{19/8}u^{5/8},
   \qquad T\le u+|v-c|\le3c^{3/8}u^{5/8}.
   $$

   Substituting gives $B\ge 2^{-190}6^{-135}3^{-157}c^{1/2}u^{15/2}\ge 2^{-910}\sqrt H$, using $u\ge1$.
3. **$R>2,\ t>1$.** Now $\epsilon=R^{-5}=(c/u)^{5/3}$, and again $c/2<v<2c$ and $|v-c|<2c\epsilon$. Since $u>8c$, one has $u=H$, $Z\ge Hc^2/2$, $T\le2H$, and $D\le4H^{1/3}c^{8/3}$. Consequently $B\ge2^{-617}c^{20}H^{-12}$. The nonzero integer $|v-c|$ is at least one, so $1\le2c^{8/3}H^{-5/3}$. Raising to the power $15/2$ gives $c^{20}\ge2^{-15/2}H^{25/2}$, and hence $B\ge2^{-625}\sqrt H$.

Squaring the bound on $B$ proves (2).

## The primitive sum

Multiplying (2) by $U^{24}Q^{72}$, applying (1) squared, and cancelling $D^{270}T^{314}$ gives

$$
                     H U^{24}Q^{72}\le2^{9500}D^{24}.
$$

Since $D/U=\prod_{i<j}|W_{ij}|$, some pair satisfies $|W_{ij}|^3\ge D/U$. Its reduced coefficients divide the original ones, and its reduced sum divides the original pair sum. Thus $r_{ij}\mid Q$, and the last inequality gives $H r_{ij}^{72}\le2^{9500}|W_{ij}|^{72}\le2^{9500}K_{ij}^{72}$. Since $K_{ij}\le2H$, the second bound follows.

For the finiteness claim, the abc conjecture with exponent $1+1/100$ gives $K_{ij}\le C r_{ij}^{101/100}$, with one constant $C$ for all primitive positive sums. Combining this with $r_{ij}^{72}\le2^{9501}K_{ij}^{71}$ bounds $K_{ij}$, because $71\cdot101<72\cdot100$. The first bound now bounds $H$ as well.

Lean proves (1), (2), the primitive-pair theorem for the original coefficient vector, and the conditional height bound. For (2), the Lean proof uses separate estimates in the ranges $16u\le c$, $4c\le v$ (with $u\le v$), and the remaining compact range. The three-range argument using (3) above is a separate hand proof. [Divisibility](../../TruthMines/RadoBoundedness/AbcDivisibility.lean) · [Height estimate](../../TruthMines/RadoBoundedness/AbcHeight.lean) · [Primitive pair and conditional bound](../../TruthMines/RadoBoundedness/AbcObstruction.lean)
