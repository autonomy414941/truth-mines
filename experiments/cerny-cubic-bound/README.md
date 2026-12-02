# A quantitative improvement below the 7/48 cubic reset bound

**Theorem.** There is an absolute integer $N$ such that every complete synchronizing deterministic finite automaton $A$ on $n\ge N$ states, over any finite alphabet, satisfies

$$
\operatorname{rt}(A)\le \bigl(7/48-10^{-20}\bigr)n^3.
$$

Here $\operatorname{rt}$ is the length of a shortest word that sends all states to one state. The improvement concerns the leading cubic coefficient. The proof gives no practical crossover size. The conjectured upper bound is $(n-1)^2$.

Shitov obtained the coefficient $8257/49923$ in 2019. In November 2026 Hong gave $8242/49923$, then $7/48$. Borisov subsequently proved a strict improvement. The explicit witness in his general-automaton proof is $7/48-1/(4000\cdot50\cdot10^{14}\cdot2^{100000000})$. The absolute improvement here over that witness is slightly less than $10^{-20}$. We use Borisov's compression estimates and replace his quadratic-length stability schedule by a corank-dependent schedule with at most 31 doublings. [Shitov](https://arxiv.org/abs/1901.06542) · [Hong, first preprint](https://hexagonmath.org/2611.00172v1) · [Hong, second preprint](https://hexagonmath.org/2611.00506v1) · [Borisov, paper and constants](https://raw.githubusercontent.com/antonborisov571/cerny-lean/cce904976550e15a378a13e424f2bf3ca7eea9c2/papers/paper1_below_7_48/main.pdf) · [Zenodo deposit](https://doi.org/10.5281/zenodo.24463928)

## Proof

Write $\lambda(r)$ for the minimum length of a word whose image has at most $n-r$ states. Let $g(r)=\lambda(r+1)-\lambda(r)$, $D(L)=\max\{r:\lambda(r)\le L\}$ and $h=n-1$. The corank of a word is $n$ minus its image size. We first assume strong connectivity. All constants below are independent of the automaton, alphabet and $n$. The Pin–Frankl bound $g(r)\le\binom{r+2}{2}$ implies that the sum of gaps with $a\le r/n<b$ is at most $(b^3-a^3)n^3/6+O(n^2)$ for $0\le a\le b\le1$. This follows by telescoping the binomial coefficients, including when either endpoint is rounded by one state.

Set $T=10^{17}$, $Q=50T$, $d=1/Q$, $L_0=\lfloor n^2/T\rfloor$, and $H=\lfloor n/2\rfloor$. We use the numbering of Borisov's pinned paper. His statements apply to the gaps of minimum lengths for *at least* the specified corank, so a jump of several coranks in one word is allowed. [Paper](https://raw.githubusercontent.com/antonborisov571/cerny-lean/cce904976550e15a378a13e424f2bf3ca7eea9c2/papers/paper1_below_7_48/main.pdf) · [Compression and stability declarations](https://raw.githubusercontent.com/antonborisov571/cerny-lean/cce904976550e15a378a13e424f2bf3ca7eea9c2/Cerny/BelowSevenFortyEight.lean) · [Plateau inequality](https://raw.githubusercontent.com/antonborisov571/cerny-lean/cce904976550e15a378a13e424f2bf3ca7eea9c2/Cerny/SubShitov.lean)

### A linear-length word of corank at least $dn$

Suppose $D(h)\ge dn$. Set $E=10^5Q$, $J=M=10^{10}Q^2$, and $\mu=3d/50$. Lemma 3.5, started at $h$, gives a word $v$ of length at most $2^J(h+n)$, of corank $C=cn\ge dn$, with $D(2|v|+h)-C\le\lfloor n/J\rfloor$. In particular $|v|=O(n)$ with a fixed implied constant.

Proposition 3.6 uses a prefix cost $p(c,x)$ and a suffix saving $S_{\rm rat}(c)$ for $c\le1/2$ and $0\le x\le1/2$. We need $S_{\rm rat}(c)-p(c,x)\ge\mu$. For $c\ge100d$, Lemma 3.4(a) gives $c/1500\ge\mu$. For $d\le c\le100d<\min(3/23,6/17)$, the definitions in Section 3.2 give

$$
S_{\rm rat}(c)=(3c+3c^2-23c^3)/48\ge c/16,
\qquad p(c,x)\le c^2(1/2-x)\le c^2/2.
$$

Thus $S_{\rm rat}-p\ge c(1/16-50d)\ge3d/50$. Proposition 3.6 imposes the payment condition only for $C\le H$. Its other requirements hold uniformly for large $n$, since $5000\le E\le n/10$, $Ec\ge100$, the stability condition holds, and $\mu\le1/1600$. With $\Omega=(M+1)(|v|+h)+1=O(n)$, it gives

$$
\operatorname{rt}(A)\le (7/48-s_1)n^3+O(n^2),\qquad
s_1=\mu-\frac{3}{10E}-\frac{E}{J}
  =\frac{59987}{5000000000000000000000000}>10^{-20}.
$$

### Small corank at both lengths

Suppose $D(h)<dn$ and $D(L_0)<n/10$. Apply Borisov's Corollary 3.11 with $D_\eta=T$, $D_{c_1}=Q$ and $R=38Q$. Indeed $T\ge10^{14}$, $Q=50T$ and $(39/38)^R\ge1+R/38>Q$. The remaining lower bounds on $n$ are fixed, specifically $n\ge\max(2(R+1)T+10T,150T^2)$. The corollary gives $\operatorname{rt}(A)\le(7/48-1/1000)n^3+(Q+20)n^2$.

### Small linear-length corank and large quadratic-length corank

It remains to treat $D(h)<dn$ and $D(L_0)\ge n/10$. The small value of $D(h)$ pays for the prefix up to $H$. Set $\beta=10^{-7}$. For $1\le r\le(1/2-\beta)n$, use Lemma 2.6 with $M=Q$ to obtain

$$
g(r)\le \frac{r(n-r)D(h)+r^2 n/Q}{n-2r}+Qn
\le \frac{d}{4\beta}n^2+Qn.
$$

Here $r(n-r)+r^2=rn$, $r\le n/2$, and $n-2r\ge2\beta n$. There are at most $n/2$ such terms. The gap $g(0)$ is at most one. The remaining at most $\beta n+1$ terms below $H$ each cost at most $n^2/8+O(n)$ by Pin–Frankl. Consequently

$$
\lambda(H)\le P n^3+O(n^2),\qquad P=\frac{d}{8\beta}+\frac{\beta}{8}.
$$

The full Pin–Frankl sum beyond $H$ costs $(7/48)n^3+O(n^2)$. We save more than $P n^3$ on a single interval in that sum.

Define $L_{j+1}=2L_j+h$ and $c_j=D(L_j)/n$. At each stage a word of length at most $L_j$ attains $D(L_j)$. This word has stability defect at most $(c_{j+1}-c_j)n$. Take the 31 consecutive rows $(l,u,z)$ of [corank-bands.csv](corank-bands.csv), dividing the three integers in each row by 10000. The half-open intervals $[l,u)$ partition $[1/10,501/1000)$. Put $w=1/1000$ and $M=10000$. The following inequalities are part of the certificate for **every** row:

$$
z\ge1/2,\quad z+w<1,\quad 1+l-2(z+w)>0,
$$

$$
B(l,u,z)=\min(u^2,u/2)
 +\left(\tfrac12+\min(u,\tfrac12)\right)
 \frac{1-z}{1+l-2(z+w)}
 \left(u-l+\frac1M\right)
 <\frac{z^2}{2}-\frac1{2000}.
$$

If $c_j\in[l,u)$ and $c_{j+1}-c_j>u-l$, then $c_{j+1}>u$. The next corank lies in a later row or beyond the table. Therefore either $c_j\ge501/1000$ by $j=31$, or some row at $j\le30$ has $c_{j+1}-c_j\le u-l$. This argument permits a jump over any number of rows and assigns exact endpoints to the row on their right.

In the latter case choose an attaining word $v$, and take any integer $r$ with $z\le x=r/n<z+w$. Proposition 3.3 applies because $1+c_j-2x>0$. After division by $n^2$, its cap is

$$
\min(c_j^2,c_j/2)+\left(\tfrac12+\min(c_j,\tfrac12)\right)
 \frac{1-x}{1+c_j-2x}\frac{D(2|v|+h)-nc_j+\lfloor n/M\rfloor}{n}
 +\frac{(M+1)(|v|+h)+1}{n^2}.
$$

All factors outside the last term are nonnegative and their product and sum are bounded from above as in $B(l,u,z)$. Also $L_j+h=2^j(L_0+h)$. The last term is at most $(M+1)2^{30}/T+O(1/n)<11/100000+O(1/n)$, uniformly in the chosen row. Hence

$$
g(r)\le (z^2/2-39/100000)n^2+O(n).
$$

Here $\binom{r+2}{2}\ge z^2 n^2/2$. Replacing Pin–Frankl on these $wn+O(1)$ indices saves at least $w(39/100000)n^3-O(n^2)$. The resulting cubic saving relative to $7/48$ is at least $w(39/100000)-P>10^{-20}$.

If $c_j\ge501/1000$ for $j\le31$, the attaining word costs at most $L_j=O(n^2)$. Sum Pin–Frankl from $D(L_j)$ onward. The resulting cubic coefficient is at most $(1-(501/1000)^3)/6$, a saving of $((501/1000)^3-(1/2)^3)/6>10^{-20}$.

### Uniformity and arbitrary automata

The four savings have a common strict margin above $10^{-20}$. Write $s$ for their minimum. All parameters, all 31 bands and all rounding constants were fixed independently of $A$ and $n$. Thus the strongly connected bound is $(7/48-s)n^3+O(n^2)$ with a uniform constant. Enlarging the quadratic constant covers the finitely many smaller state counts by Pin–Frankl, regardless of alphabet size. Any synchronizing automaton has a unique sink strongly connected component. Its restriction is synchronizing and, by Lemma 2.1, sending every state into that component adds at most $n^2$ letters. Applying the strongly connected bound at the sink size $m\le n$ gives $(7/48-s)n^3+O(n^2)$ for every automaton. The fixed margin $s-10^{-20}>0$ absorbs the quadratic term for all sufficiently large $n$.

## Reproduction

Run the two standalone verifiers with Python 3 from this directory.

```sh
python3 -B verify.py
python3 -B independent.py
```

Claude Opus 5.5 audited the proof against the pinned upstream lemmas and the 31-row table, without reading the primary verifier. Its [independent implementation](independent.py) tests the cap by integer cross-multiplication and expands the upstream payment polynomials in a Bernstein basis. It passed 46 checks and rejected all 19 negative controls, including a gap in the corank partition, an excessive dyadic depth and a corrupted polynomial coefficient. The [primary verifier](verify.py) uses rational endpoint bounds and rejects three negative controls.

The inequalities in the table are sufficient conditions over entire rational intervals. No transition table sampling or floating-point eigenvalue calculation enters the proof. The Python certificate checks the new numerical estimates. The cited automata lemmas and the derivation above supply the mathematical implications.

The search on December 2, 2026 included arXiv, Zenodo, GitHub and the November preprints. The strongest explicit general coefficient located was Borisov's. The [search record](prior-work.md) lists the automated venues and hits.
