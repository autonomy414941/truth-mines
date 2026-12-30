# Exponential separation in support density for one explicit family

2026-12-30 · [Many-part comparison](README.md#3-a-finite-comparison) · [Local checks in Lean](../../TruthMines/Results/FunctionalScreening/README.md)

## Result

There is a **single explicit family** of binary-linear word sets C on d blocks of alphabet size $q=2^d$, with d growing through powers of two, for which the following holds over every computation field. Put $N=dq$. For each fixed $A>0$ there exists $\delta>0$ such that, eventually, every circuit of size $s\le N^A$ satisfies

$$
|\operatorname{supp}Y\cap C|\ge q^{(1/2-\delta)d}
\quad\Longrightarrow\quad
|\operatorname{supp}Y|>q^{\delta d}|\operatorname{supp}Y\cap C|.       \tag{7}
$$

The same $\delta$ works in each of these settings, with $0\le h\le\delta d$ integral.

1. Y consists of the ordinary coefficients of monomials with one variable in each block. Arbitrary other terms and arbitrary degrees are permitted.
2. Y is the projected sum $Y_h$ of coefficients with the same support and degree through $d+h$, as defined in the [main text](README.md). This includes the mixed Boolean differences of any polynomial of degree at most $d+h$.
3. Y is the table of the circuit's values on inputs with exactly one hot bit per block. In this case the actual output degree is at most $d+h$.

Each assertion includes the corresponding Zariski closure of the tables over the algebraic closure. Depth, fan-out and intermediate degrees are unrestricted, and affine inputs are free. In particular for the ordinary case a polynomial-size circuit cannot retain a $q^{-o(d)}$ fraction of the designated monomials while introducing only a $q^{o(d)}$ factor of support inflation. A circuit may use arbitrary nonzero coefficients at the retained positions.

## 1. A fixed polynomial exponent and a group size

First work over an alphabet of size Q, $w_0=\log Q$, with $(\log d)^{3/2}=o(w_0)$, and $s\le Q^a$ for a fixed a. Here Q is a prime power. Take a **fixed** integer $b\ge16(1+2a)^2$. Choose a fixed even L dividing d with

$$
\frac{\pi b}{4L}+\frac{\sqrt{4\pi\ln(L+1)}\sqrt b}{L}<\frac1{256}.    \tag{8}
$$

We only consider d divisible by L in this step. In each of $g=d/L$ consecutive groups use a linear code on L letters over the alphabet field with bijective half projections, for example polynomial evaluations of degree below $L/2$. Let C be their direct product. Throughout this step the logarithms in parameters such as $\theta$ are to base Q.

**Local screening.** Put $T=\sqrt{2\ln(4096 b)}$. Choose a small fixed $0<\gamma<1$ and then a fixed $0<\alpha<\gamma/(2L)$ such that

$$
2\alpha\sqrt b + \sqrt{2\pi}\,Tb(3\alpha+\gamma)<1/256.
$$

Assume toward a contradiction that $h\le\alpha d$, $\theta\le\alpha d$ and $\log_Q R\le\alpha d$. Call a word far if it violates at least $\lceil\gamma g\rceil$ groups. In each group independently impose one uniform linear combination, over the alphabet field, of the defining parity checks of that group. A violated group passes with probability $1/Q$. All codewords pass. The finite **localScreen** lemma therefore gives a simultaneous choice leaving at most

$$
E Q^{-\lceil\gamma g\rceil}\le M Q^{-\gamma d/(2L)}\le M/d^2
$$

far entries in the support. This calculation does not require independence between words.

The surviving near words can be numerous. For each fixed set of fewer than $\gamma g$ violated groups, count preimages of a projection onto J. In each violated group permitting all words adds a factor at most $Q^{L/2}$ to the valid fiber bound. Indeed if u letters are observed, the exponents are $L-u$ and $L/2-\min(u,L/2)$. There are at most $2^g$ possible sets of violations. Thus the parameter $\eta$ in (3) can be taken to be

$$
\eta=\gamma d/2+g/w_0.
$$

For the terminal excess take $\rho=\log_Q R\le\alpha d$. This is an upper bound even before screening.

For each group the test is an additive constraint on the vertices that output letters of that group. Its border rank there is at most Q by the argument of [Section 4](README.md#4-one-shared-additive-test). On a star the constraint uses at most L sites of norm at most $1/\sqrt b$, with a possible extra site at the origin. Multiply these masks by using a **separate** shared label for each group, multiplying its local factors into the vertex tables. No single label must be broadcast to all sites. The extra normalized cost is bounded by

$$
F\le g\sqrt{4\pi\ln(L+1)}/\sqrt b.
$$

Now divide (3) by $d/b$. The group loss and test cost together are below $1/256$ by (8). The repeat loss and entropy loss, excluding the tail, are at most $1/256+o(1)$ by construction. The tail contributes $1/2048$, and the star-count term is $o(1)$. This contradicts $1/32$ on the left. This proves (7) at Q with constant $\alpha$ for $Y_h$, including $h=0$.

The [anchoring argument](README.md#5-only-one-hot-inputs-are-needed) gives the same assertion for evaluation with a smaller constant. To absorb $s+O(d)$, start with the bound $Q^{a+1}$ in the choice of b. With $\log_Q R\le\alpha d/8$ the increase in h is at most $\alpha d/4+o(d)$ by (6). The increases in $\theta$ and $\log_Q R$ are $o(d)$. Thus $\alpha/8$ suffices for all three models.

## 2. One family for every exponent

Taking L fixed forever would be inadequate. The product of its group polynomials can itself be computed in $O(d Q^{L/2})$ gates by enumerating group words. Instead, use the following independent components in each alphabet letter.

Let $d=2^t$, $J=\lfloor t/4\rfloor$ and q as in the result. A letter has d bits. For each $1\le j\le J$ use $d/2^j$ bits for an alphabet of size $Q_j=2^{d/2^j}$. In that component put the preceding product code on all d positions with group length $L_j=16^j$. These lengths divide d and $Q_j\ge L_j$ for sufficiently large d. The remaining $d/2^J$ bits in each letter form one final component with equality in consecutive pairs of positions. Require all component codes to hold. Then $|C|=q^{d/2}$ and C is binary-linear. Half projections need not be bijective for this entire product.

The choices are effective. For example construct the fields by quadratic extension from the binary field. At each stage choose the first element of the current binary vector space basis having absolute trace one. Such an element exists since the trace is a nonzero linear functional. Adjoin a root of $Z^2+Z+a$ with this a. The image of $z\mapsto z^2+z$ is exactly the trace-zero subspace by counting, so the polynomial is irreducible. This gives a fixed basis ordering by concatenation. Use the first $L_j$ distinct field elements in binary order as evaluation points. Polynomial interpolation tests membership in time polynomial in d, hence polynomial in the number of bits used to specify a word. The associated set-multilinear polynomial is an explicit sum over binary witnesses for the codeword.

Fix A only now. In component j the size bound $N^A\le q^{2A}$ is at most $Q_j^{2A2^j}$. Take

$$
a_j=2A2^j,\qquad b_j=\lceil16(1+2(a_j+1))^2\rceil .
$$

For sufficiently large **fixed** j, (8) holds with $b_j,L_j$, because $b_j=O_A(4^j)$ while $L_j=16^j$. Fix one such j. Eventually $j\le J$ and its alphabet meets the growth condition. Let $\beta>0$ be its common constant from the preceding step.

Bin the hits according to the word in all other components. Keep only bins valid in those components. There are $(q/Q_j)^{d/2}$ possible bins, all hits lie in them and at most E errors lie in them. By the [two-count pinning lemma](../sparse-table-screening/README.md#4-shortening-with-errors) one bin retains hit fraction at least half the original and has error/hit ratio at most twice the original. At each position set variables outside its specified letters in the other components to zero, renaming the remaining $Q_j$ variables. This is an affine substitution. The selected table is exactly this bin in all three models, including after taking closure. No extraction of a large homogeneous component is involved.

If (7) failed at $\delta=\beta/(4\cdot2^j)$, the restricted table would have $\theta\le 2^j\delta d+\log_{Q_j}2$, $\log_{Q_j} R\le 2^j\delta d+\log_{Q_j}2$ and $h\le\beta d$. This contradicts the fixed-component result. The chosen j and the resulting $\delta$ can depend on A. The original family does not.

## 3. What the result leaves open

The tradeoff concerns support. It does not control a norm of coefficient error, nor can it distinguish a tiny nonzero coefficient from a large one. Over a Boolean promise the linear tests defining C have a small implementation using parity. The degree restriction in the evaluation assertion cannot simply be dropped.
