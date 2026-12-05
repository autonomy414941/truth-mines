# A strict gap in the asymptotic Wilf density

Take $\mathbb N=\{0,1,2,\ldots\}$. Let $S\subset\mathbb N$ be a cofinite additive submonoid of multiplicity $m$, embedding dimension $e$, and conductor $c>0$. Write $n=|S\cap[0,c)|$. Wilf asked whether $en\ge c$. For fixed $e$, Zhai proved that $n/c\ge 1/e-\varepsilon$ outside a finite set for every $\varepsilon>0$. He then asked whether the limiting infimum over $m\to\infty$ is exactly $1/e$. [Wilf (1978)](https://doi.org/10.2307/2320864) · [Zhai, Theorem 2 and §5, Question 1](https://arxiv.org/pdf/1111.2779)

**Theorem.** For every $e\ge3$ there are explicit rational constants $b_e>0$ and $C_e$ such that
$$
 m>e,\quad c>C_e \qquad\Longrightarrow\qquad \frac nc>\frac1e+b_e.
$$
Consequently only finitely many numerical semigroups of each fixed embedding dimension can violate Wilf's inequality. For Zhai's function
$$
 F(M,e)=\inf\{n(S)/c(S): e(S)=e,\ m(S)>M\},
$$
one has $\lim_{M\to\infty}F(M,e)\ge 1/e+b_e$ for every $e\ge3$. Thus the answer to the equality question is negative in every such dimension. For $e=2$ the limit is $1/2$.

The proof uses two properties of the factorizations of the Apéry set. They form a downset, and distinct points give distinct residues. Small slack in Zhai's downset inequality would force this set to contain the grid points of almost a whole simplex. Taking signed differences would then require more than $m$ different residues. We give effective estimates even when the coordinate spacings have widely different sizes. The proof leaves the exact limit for $e\ge3$ undetermined and a finite, generally very large range of conductors to check at each $e$.

## Apéry representatives

Write the minimal generators as $m,g_1,\ldots,g_d$, with $d=e-1$. Let $a_r$ be the least element of $S$ in residue $r\bmod m$, $0\le r<m$. These are its Apéry representatives. The largest missing integer is $\max_r a_r-m$, since the elements in residue $r$ are $a_r+m\mathbb N$. In particular $\beta:=\max_r a_r=c+m-1$. The number of gaps in that class is $(a_r-r)/m$, so the genus is $\sum_r a_r/m-(m-1)/2$.

No factorization of an $a_r$ uses $m$. Choose its lexicographically first exponent vector in the generators $g_i$, and let $B\subset\mathbb N^d$ consist of the $m$ chosen vectors. Write $w(x)=\sum_i g_i x_i$. If $x\in B$ and $0\le y\le x$ coordinatewise, an improvement of $y$ in its residue, first by weight and then lexicographically, would improve $x$ after adding $x-y$. Thus $B$ is a downset. Each coordinate unit belongs to $B$ by minimality of the generators. The map $x\mapsto w(x)\bmod m$ restricts to a bijection on $B$. These are the representatives used by Zhai. [Zhai, proof of Theorem 1](https://arxiv.org/pdf/1111.2779)

Put $\lambda_i=g_i/\beta$, take $b$ uniformly in $B$, and let $X_i=\lambda_i b_i$. Its support lies in the simplex $\Delta=\{x\ge0:\sum x_i\le1\}$. For a fixed choice of the coordinates other than $i$, the possible integer $i$-coordinates form an interval $\{0,\ldots,L_i\}$. Define
$$
 C_i=1-\sum_{j\ne i}X_j,\qquad S_i=C_i-\lambda_i L_i,\qquad
 \eta=\sum_i\mathbb E S_i.
$$
The fiber endpoint belongs to the scaled simplex, so $S_i\ge0$. Conditional on the fiber, $X_i$ has mean $\lambda_iL_i/2$. Taking expectations gives
$$
 \mathbb E S_i=1-\mathbb E\sum_j X_j-\mathbb E X_i,\qquad
 \eta=d-(d+1)\mathbb E\sum_j X_j.                                      \tag{1}
$$
Combining (1) with the genus formula gives the two exact identities
$$
 n=\frac{\beta(1+\eta)}e-\frac{m-1}{2},\qquad
 en-c=\beta\eta-\frac{(e-2)(m-1)}2.                                    \tag{2}
$$
The column summation is due to Zhai. Yu explicitly records the nonnegative endpoint deficit and uses it for a lower bound in terms of the second generator. [Zhai, Lemma 3](https://arxiv.org/pdf/1111.2779) · [Yu, December 2026](https://zenodo.org/records/24804505)

## A finite estimate

**Lemma 1.** Let $B\subset\mathbb N^d$ be any finite downset containing the coordinate units and let the weights $g_i$ be positive real numbers. Put $\beta=\max_B w$, and define $\eta$ by (1). If $B$ differs from every ordinary simplex $P_h=\{x\in\mathbb N^d:\sum x_i\le h\}$, then $H:=|B|\beta\eta\ge\beta/2$.

For a fiber of cardinality $k$ with last point $y$, its contribution to $H$ is $k(\beta-w(y))$. Suppose first that some point of weight at most $\beta$ is missing. Choose a coordinatewise minimal such point $z$. For each $z_i>0$, the $i$-fiber ending at $z-\mathbf e_i$ has cardinality $z_i$. Their combined contributions are
$$
 |z|_1(\beta-w(z))+w(z)\ge\beta .
$$
This minimal-hole argument also occurs in Yu's proof. [Yu](https://zenodo.org/records/24804505)

It remains to consider the full sublevel set $B=\{w\le\beta\}$. If all the integers $\lfloor\beta/g_i\rfloor$ equal $h$, then $\beta/(h+1)<g_i\le\beta/h$ for all $i$ and $B=P_h$. Otherwise choose two coordinate weights $a,G$ with $\lfloor\beta/a\rfloor>\lfloor\beta/G\rfloor=h\ge1$. In particular $(h+1)a\le\beta$ and $hG\le\beta$. The $G$-axis contributes $(h+1)(\beta-hG)$.

For each $k=0,\ldots,h-1$, the interval $[(k+1)G-a,(k+1)G)$ contains one number $R=\beta-sa$ with $s$ an integer. Since $0<R<hG\le\beta$, this corresponds to a positive integer $s$ and to a point $s\mathbf e_a\in B$, where the subscript designates the chosen axis of weight $a$. The $G$-fiber there contains $k+1$ points and has endpoint deficit $R-kG\ge G-a$. These fibers are distinct. Adding their contributions to that of the axis gives
$$
 H\ge (h+1)\beta-\frac{h(h+1)}2(a+G)\ge\frac\beta2.
$$
The bound as a statement about weighted downsets is sharp. With weights $(1,2)$, the four points $(0,0),(1,0),(2,0),(0,1)$ give $H=1$ and $\beta=2$. The two weights in this example could not both be minimal semigroup generators.

**Lemma 2.** If $d,h\ge2$, $P_h$ cannot be a system of distinct representatives for all the elements of a group of order $|P_h|$ under an additive map from $\mathbb Z^d$.

Write $z=z^+-z^-$ for the coordinatewise positive and negative parts. In the set $D=\{z\in\mathbb Z^d:|z^+|_1\le h-1,\ |z^-|_1\le1\}$, any difference has both parts in $P_h$. Equal residues of two different members of $D$ would give two distinct points of $P_h$ with equal residues. Yet counting first the nonnegative vectors and then the vectors with a single coordinate equal to $-1$ gives
$$
 |D|=\binom{h+d-1}{d}+d\binom{h+d-2}{d-1}>\binom{h+d}{d}.
$$
The last inequality is equivalent to $(h-1)(d-1)>0$. This discrete simplex obstruction is also used by Yu. [Yu](https://zenodo.org/records/24804505)

For $d=e-1\ge2$ and $m>e$, the downset $B$ has more than $d+1$ elements, so Lemma 2 excludes every possible $P_h$. Lemma 1 gives $\eta\ge1/(2m)$. Equation (2) then already proves Wilf whenever $c+m-1\ge m(e-2)(m-1)$. For instance, any violation at $(m,e)=(24,5)$ must have $c\le1632$.

## A uniform relative deficit

Fix $d=e-1\ge2$. Set
$$
 \gamma=\frac1{128d(d+1)},\quad v=\frac1{4(d+1)},\quad r=\frac{v\gamma}{32},
 \quad t=1-\frac1{16d},\quad M_0=(1+1/r)^d,
 \qquad
 \delta_d=\min\left\{\frac1{2M_0},\,v,\,2vr,\,
                \frac{\gamma}{d}\left(\frac{\gamma^2}{2}\right)^d\right\}.
$$
We claim that $\eta\ge\delta_d$ for every $m>e$. Lemmas 1 and 2 suffice when $m\le M_0$. Suppose henceforth that $m>M_0$ and $\eta<\delta_d$.

**First, every mesh size is less than $\gamma$.** Since $m\le\prod_i(1+1/\lambda_i)$, some $\lambda_j=a\le r$. Suppose a different $\lambda_i=b\ge\gamma$. By (1),
$$
 \mathbb E X_j=(1+\eta)/(d+1)-\mathbb E S_j\ge3v .
$$
The width $Y=\lambda_jL_j$ of the random $j$-fiber has mean $2\mathbb E X_j\ge6v$. As $0\le Y\le1$, the fibers of width $Y\ge2v$ have total probability at least $4v$.

Fix one such fiber. Its values of $C_i$ are equally spaced by $a$ within $[0,1]$. There are at most $1/\gamma+2$ multiples of $b$ within distance $r$ of this interval, since $2r<b$. Each interval of length $2r$ contains at most $2r/a+1$ sites. The fraction of the fiber within distance $r$ of $b\mathbb Z$ is therefore at most
$$
 (1/\gamma+2)\frac{2r+a}{Y}
 \le (1/\gamma+2)\frac{3r}{2v}<\tfrac12 .
$$
As $S_i\ge\operatorname{dist}(C_i,b\mathbb Z)$, this gives $\mathbb E S_i\ge2vr$, a contradiction.

**Second, every mesh point of $t\Delta$ belongs to the scaled downset.** Starting in its uniform distribution, refresh one coordinate $i$ by setting
$$
 b_i'=\lfloor U(L_i+1)\rfloor,\qquad U\ \text{uniform in }[0,1).
$$
Use an independent $U$ at each refresh. This draws from the exact conditional distribution on the fiber, so each individual step preserves the uniform distribution. Also
$$
 \left|\lambda_i b_i'-U C_i\right|\le \lambda_i+S_i ,
$$
since $U\lambda_i(L_i+1)-U C_i=U(\lambda_i-S_i)$ and the rounding error lies in $(-\lambda_i,0]$.

Fix $z\ge0$ with $\sum z_i\le t$ and perform two sweeps, each in the order $1,\dots,d$. In the first sweep ask that all the uniforms lie in $[0,\gamma/2]$. For every refreshed coordinate,
$$
 \lambda_i b_i'\le U(\lambda_i L_i+\lambda_i)
 = U(C_i-S_i+\lambda_i)\le(\gamma/2)(1+\gamma)<\gamma .
$$
This uses only $S_i\ge0$ and therefore applies throughout the first sweep without any upper bound on its slacks.

During the second sweep, if $C_i\ge z_i+5\gamma$, ask that $U$ lie in
$[(z_i+2\gamma)/C_i,(z_i+3\gamma)/C_i]$. In every other state ask for $[0,\gamma]$. Each requested interval has conditional probability at least $\gamma$. All requests in both sweeps therefore hold with probability at least $p=(\gamma^2/2)^d$. In the original, unrestricted process the marginal law before each refresh is uniform. By Markov's inequality the probability that *some* second-sweep slack exceeds $\gamma$ is at most $\sum_i\mathbb E S_i/\gamma=\eta/\gamma<p$. Consequently at least one trajectory satisfies the interval requests and has every second-sweep slack at most $\gamma$.

Along that trajectory, induction gives $C_i\ge z_i+5\gamma$ at each second-sweep step. Indeed, processed coordinates $j$ are at most $z_j+5\gamma$, unprocessed ones are below $\gamma$, and $1-t\ge5d\gamma$. The interval request and the rounding estimate now put the refreshed coordinate in $[z_i,z_i+5\gamma]$. The final point dominates $z$. Downward closure now gives every point in $t\Delta\cap\prod_i\lambda_i\mathbb Z$.

**Third, residue injectivity contradicts the inner simplex.** Let
$$
 K_s=\{z\in\mathbb R^d:|z^+|_1\le s/2,\ |z^-|_1\le s/2\}.
$$
For two mesh points in $K_t$, the positive and negative parts of their difference are mesh points in $t\Delta$. Both belong to the scaled downset. Therefore distinct mesh points in $K_t$ give distinct residues under the homomorphism on their unscaled integer coordinates.

Round each coordinate of $x\in K_{t-2d\gamma}$ down to a multiple of $\lambda_i$, including negative coordinates. This never increases $|x^+|_1$ and increases $|x^-|_1$ by at most $d\gamma$. The rounded point is in $K_t$, and $x$ lies in its translate of the mesh box $\prod_i[0,\lambda_i)$. There are at most $m$ such boxes. Conversely, the $m$ boxes based at points of the scaled downset have pairwise disjoint interiors and lie in $(1+d\gamma)\Delta$. We obtain
$$
 \operatorname{vol}(K_{t-2d\gamma})\le m\prod_i\lambda_i
 \le (1+d\gamma)^d/d!.
$$
Splitting $K_s$ by orthant gives $\operatorname{vol}(K_s)=(s/2)^d\binom{2d}{d}/d!$, since $\sum_j\binom dj^2=\binom{2d}{d}$. The ratio $\binom{2d}{d}/2^d$ increases with $d$ and equals $3/2$ at $d=2$. Bernoulli's inequality gives $(t-2d\gamma)^d\ge1-1/16-1/64=59/64$. Finally $(1+d\gamma)^d\le\exp(d^2\gamma)\le1/(1-d^2\gamma)\le128/127$. As $(3/2)(59/64)>128/127$, the volume bounds contradict each other. This proves $\eta\ge\delta_d$.

## The conductor threshold and the limiting question

Every integer in $[c,2c]$ has a representation in the $e$ generators, and every coefficient in such a representation is at most $2c/m$. Consequently $c+1\le(1+2c/m)^e$, as in Zhai's Lemma 4. Set
$$
 C_e=(1+2e/\delta_{e-1})^e-1,\qquad b_e=\delta_{e-1}/(2e).
$$
When $c>C_e$, this count gives $m/c<\delta_{e-1}/e$. If $m>e$, (2) gives
$$
 \frac nc\ge\frac{1+\eta}{e}-\frac{m}{2c}>\frac1e+b_e.
$$
For $m=e$, the multiples of $m$ below $c$ already imply $en\ge c$. Equality occurs at arbitrarily large $c$, for example in $\langle m,hm+1,\ldots,hm+m-1\rangle$ with integer $h\ge1$, where $c=hm$ and $n=h$. Finitely many gap sets have $c\le C_e$. Also $e\le m$, since at most one minimal generator other than $m$ can occur in each nonzero residue. These facts prove the asserted finiteness. For scale, the resulting universal conductor cutoff $C_5$ has 168 decimal digits. The separate bound $c\le1632$ above uses the additional hypothesis $m=24$.

The case $e=1$ consists only of $\mathbb N$ and satisfies Wilf trivially. The set defining $F(M,e)$ is nonempty for every $M$, as $\langle m,m+1,\ldots,m+e-1\rangle$ has embedding dimension $e$ for $m\ge e\ge2$. Its infimum increases weakly with $M$ and is bounded by 1. Because $c\ge m$, the strict density theorem bounds its limit from below by $1/e+b_e$ for $e\ge3$. For $e=2$ the Apéry representatives are $0,g_1,\ldots,(m-1)g_1$ and their mean is $\beta/2$, giving $n=c/2$ identically.

## Related results and verification

Zhai's §5 asks for the limiting infimum and, in his notation, “in particular, is it equal to $1/k$?” The uniform relative deficit above resolves the latter question. The use of the residue map matters: weighted simplices among unrestricted downsets can approach equality in the mean-weight inequality. Hellus, Rechenauer and Waldi studied lattice tiles arising from semigroups, and obtained quantitative bounds on the Wilf density in subsequent work. [Zhai](https://arxiv.org/pdf/1111.2779) · [Variants on a question of Wilf](https://arxiv.org/abs/1804.06141) · [Distributions of weights](https://arxiv.org/abs/1804.06146) · [Lower bounds on density](https://arxiv.org/abs/2107.06752)

Yu bounds the unnormalized $H$ in terms of the second generator, including a sharp exceptional family at $(m,e)=(4,3)$. Lemma 1 instead compares $H$ with the largest Apéry weight. The uniform result compares $H$ with $m$ times that weight. Chatterjee, Mandal and Mohan give sufficient conditions depending on $\lceil m/e\rceil$ and arithmetic hypotheses. Their multiplicity threshold grows like half the fourth power of that ratio. [Yu](https://zenodo.org/records/24804505) · [Chatterjee–Mandal–Mohan](https://arxiv.org/abs/2612.02495)

Recent related calculations concern a fixed-multiplicity infimum for $mn/c$, a positive surplus along one three-generator family with $m=6$, and limiting laws in a four-generator parameter family. Schubr treats a generalized inequality for dimension at least two on semigroups of lattice vectors. [Fixed multiplicity](https://github.com/vincentkoc/solved-conjectures/pull/1289) · [Three-generator family](https://github.com/The-Last-Math-Competition/The-Last-Math-Competition/pull/714) · [Du](https://zenodo.org/records/23555352) · [Schubr](https://zenodo.org/records/24694444)

The two standard-library verifiers exercise finite identities, equality cases, resampling and signed-grid controls. Independent reviewers also checked the proof of the uniform bound. The scope of the reviews and the numerical controls is recorded in the [audit notes](audit.md). Run the verifiers from this directory.

    python3 -E -B -O verify.py
    python3 -E -B -O independent.py
