# Multi-copy Bell nonlocality from realignment

Does every bipartite entangled state violate a Bell inequality on finitely many
copies, using only local joint measurements? This is the question in
[Barizien, Brunner, Donnadieu and Sekatski](https://arxiv.org/abs/2612.24527),
Sections I and II.

**Every state detected by realignment violates a finite binary-output Bell
inequality on all sufficiently large tensor powers.** Detection after a fixed
pair of local filters also suffices, however small their joint success
probability. The Bell test keeps every trial. This gives a sufficient
condition for the open problem, which remains open for general entangled states.

## Statement and scope

Let $U,V$ be linear maps with $U^*U,V^*V\le I$ and put
$\tau=(U\otimes V)\rho(U\otimes V)^*$, with $s=\operatorname{tr}\tau>0$.
The identity maps are allowed. Realign by
$R(\tau)_{(a,a'),(b,b')}=\tau_{(a,b),(a',b')}$.
The hypothesis is the [computable cross-norm](https://arxiv.org/abs/quant-ph/0205054)
or [realignment](https://arxiv.org/abs/quant-ph/0205017) condition
$\|R(\tau)\|_1>s$. Lean uses its dual form directly. There must be a complex
matrix $W$ of Euclidean operator norm at most one with

$$
r=\left|\sum_{i,j} W_{ij} R(\tau)_{ij}\right|>s.
$$

Conjugation has been absorbed into $W$. No singular value decomposition is
needed to apply the theorem with an explicit $W$.

* [Statement.lean](Statement.lean) defines `Violates` and states `Claim.filtered_nonlocality`, `Claim.realignment_nonlocality`, and `Claim.horodecki_nonlocality`; [Solution.lean](Solution.lean) proves `filtered_nonlocality` and `realignment_nonlocality` (via [Nonlocality.lean](Nonlocality.lean)) in the namespace `TruthMines.Results.BellRealignment`.
* In [Statement.lean](Statement.lean) (with helper lemmas in [Effects.lean](Effects.lean)), `Violates` fixes finite question sets, two binary POVMs indexed by the questions, and real coefficients on
  the joint yes probabilities. The expected payoff exceeds an upper bound
  valid for **every** pair of local response functions into $[0,1]$. By
  linearity this includes shared randomness. Both the yes effect and its
  complement are checked positive semidefinite.
* [Solution.lean](Solution.lean) (via [Horodecki.lean](Horodecki.lean)) proves `horodecki_nonlocality`
  for a positive-partial-transpose (PPT) family, including full-rank states.

## Why this reaches bound entanglement

[Palazuelos](https://arxiv.org/abs/1205.3118) showed superactivation.
[Cavalcanti et al.](https://arxiv.org/abs/1207.5485) treat states useful for
teleportation. [Barizien et al.](https://arxiv.org/abs/2612.24527) reach all
distillable states using a loss-tolerant test for a maximally entangled
fraction. Such a fraction cannot exceed the separable threshold for PPT
states, even after local filtering. [Huff](https://hexagonmath.org/abs/2612.02235v1),
Section 8, gives perfect play from unextendible families of kernel products
in tensor powers. Full-rank states have no such products. Our separation is
a strict score advantage and does not require perfect play.

Take $\sigma_a$ from [Horodecki, Horodecki and Horodecki](https://arxiv.org/abs/quant-ph/9806058),
equations (2), (4) and (5). For $3<a\le4$, the whole bound-entangled interval,
the theorem applies to $(1-p)\sigma_a+pI/9$ whenever

$$
0\le p < \frac{3(a-3)}{5+3a}.
$$

The witness shifts the three diagonal coordinates cyclically and fixes
the other six coordinates. Its pairing is $p/3+(1-p)(4+a)/7$. Lean checks
normalization, positivity, PPT, positive definiteness when $p>0$, and the
Bell violation. For instance $a=4$ permits $p<3/17$. The noise bound is
sufficient and no single-copy locality claim is made.

## Construction

In local dimension $D$ a question consists of two independent uniform sign
vectors $x,y$ and an independent uniform fourth root of unity $w$. Set
$z=y+wx$ and use the yes effect $E=zz^*/(4D)$. With
$\chi_{ij}=wx_i y_j$, averaging over $w$ isolates one cross term.
[Tomography.lean](Tomography.lean) gives

$$
\mathbb E E=I/(2D),\qquad
\mathbb E[\chi_{ij} E_{ba}]=\mathbf 1_{(i,j)=(a,b)}/(4D).
$$

For the two parties take independent questions and pay only on joint yes.
The coefficient is the real part of $\sum_{ij}W_{ij}\chi_i\chi'_j$ minus
$t^4$, with cutoff $t\ge1$. Rotate $W$ so the pairing is positive.
[Quantum.lean](Quantum.lean) and [Tensor.lean](Tensor.lean) give the exact
payoff with $W^{\otimes n}$ on $n$ copies, in output dimensions $D_A,D_B$,

$$
\frac{r^n-4t^4s^n}{16D_A D_B}.
$$

Each party measures with the pulled-back effect, e.g.
$(U^{\otimes n})^* E U^{\otimes n}$, and its complement. This explains
the factor $s^n$ in the cost and why no postselection occurs.

For a response $0\le f\le1$, [Signs.lean](Signs.lean) and
[Classical.lean](Classical.lean) bound the Euclidean norm of
$\mathbb E[f\chi]$ by $t^2\mathbb E f+2(t+D)e^{1/2-t}$.
The first-level estimate uses the exponential moment of a sign sum with
unit coefficient vector. Apply it in each sign vector and average over
the phase. If the error term on both sides is at most $\delta\le1$,
contraction and subtraction of the mean cost leave classical value at
most $3t^2\delta$. [Scale.lean](Scale.lean) takes $t$ linear in $n$ with
large enough slope to make $\delta\le s^n/(16D_A D_B)$. Eventually
$(r/s)^n>7t^4$, giving the strict gap. The question sets are large and
the argument is asymptotic in the copy count.
