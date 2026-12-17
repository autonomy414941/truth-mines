# A regular exponential-tail test class for Fourier entropy–influence

Use natural logarithms. Let (D) be the degree sampled from the squared Walsh spectrum, and (I=\mathbb E D). There are absolute positive constants (c,C) such that, to prove the [Fourier entropy–influence conjecture](https://doi.org/10.1090/S0002-9939-96-03732-X), it is enough to prove it for balanced Boolean functions on (n) bits satisfying
$$
 c\log n \le I\le C\log n,qquad
 \max_i I_i \le C(\log n)/n,qquad
 \mathbb E\exp(cD/I)\le C.
$$
In particular, adding the hypothesis \(\mathbb E D^2=O(I^2)\) to this class does not make the conjecture easier in the sense of logical implication. The result is a reduction, not a solution to either version of the conjecture.

## Data blocks

Given a fixed nonconstant sign (f), pad it to (b) coordinates with (b) a power of two, put (q=I(f)>0), and let (k) tend to infinity. Build a block (h) from the product of (k) copies by using a uniform helper address in `[b]` to apply the same circular shift to each copy, and multiply by an independent fair sign. The block is balanced. Replace each helper and fair-sign input by a disjoint fixed-depth balanced recursive ternary majority with individual influence at most (q/b). This depth depends on (f) only. Conditional on the physical helpers the data function is a signed permuted tensor product. All (kb) data influences are (q/b); the other influences are at most (q/b) by the chain rule for disjoint balanced substitutions. Thus (I(h)=kq+O_f(1)).

By Parseval the marginal squared law on the data coordinates is the average of the shifted tensor laws, so (H(h)\ge kH(f)), and the data degree has the law of a sum of (k) independent copies of (D_f). The number of helper frequencies in a sample is at most a fixed number depending on (f).

## First-trigger selector

Take \(M=\lceil e^{kq}\rceil\) and \(R=\lceil 4Mb/q\rceil\). At stage (j), with probability (r_j>1/R) of reaching it, use a fresh width \(w_j=\max(2,\lceil\log_2(Rr_j)\rceil)\) block, successful when all bits are one, with probability (p_j=2^{-w_j}). Subtract (r_jp_j) from (r_j) and stop when the remaining probability is at most (1/R). These decrements lie in ([1/(4R),1/R]). Group consecutive stages by the integer part of (M) times the cumulative mass of their predecessors. Add the terminal event to the final label. Each label has mass at most (1/M+2/R), and no more than (M) are used. One can allocate all (M) blocks regardless of unused labels. The selector uses (O(R\log R)) bits with maximum width (W=O(\log R)).

Let (F) evaluate (h) on the selected block. Its balance is exact. Its payload influence is exactly (I(h)), and no payload coordinate has influence greater than (O(q/(Mb))). A stage bit can change the outcome only when its stage is reached and all its other stage bits are one, so its influence is at most (2r_jp_j\le2/R). The selector's total influence is at most (2\sum_j w_jr_jp_j\le2W). Hence (n=\Theta(Mkb)), (I(F)=\Theta(kq)=\Theta(\log n)), and all individual influences are (O((\log n)/n)), with absolute constants for sufficiently large (k) depending on (f).

The selector indicators (Q_l) are supported on disjoint physical events. Because (h) is balanced, whenever a coefficient of (Q_lh(x^l)) is nonzero, its frequency on the entire block (l), including its helper coordinates, is nonempty, and all other payload blocks are empty. The original (kb) coordinates alone may have empty frequency. Thus these terms are disjoint in frequency. Parseval makes the spectral mixture weight of label (l) exactly the squared norm of its indicator, which is its physical probability. Conditional on the label, the selector and whole-block degrees are independent, with the same whole-block law for every label. In particular (H(F)\ge H(h)\ge kH(f)) and (H(F)/I(F)\ge cH(f)/I(f)).

## Exponential moment

Fix (s>0) with (u=e^s-1<1). For any nonzero real function (v) on selector bits, its normalized moment is
$$
 L(v)=\frac{\sum_T e^{s|T|/W}\widehat v(T)^2}{\|v\|_2^2}.
$$
For a one-block failure indicator at stage (j), its nonempty normalized spectral mass is (p_j). Thus (L\le1+up_j). The moment multiplies over products on disjoint blocks.

A nonfinal group label indicator is a product of the failures before that group and (1-G), where (G) is the product of all failure indicators inside the group. Write (b_0=\Pr(G=1)\) and (A=\sum p_j) inside the group. Subtracting (G) from 1 changes only its empty coefficient in magnitude comparisons to (G), giving
$$
 L(1-G)-1=\frac{b_0}{1-b_0}(L(G)-1)\le\frac{b_0}{1-b_0}(e^{uA}-1)\le u,
$$
since (b_0\le e^{-A}) and (e^{uA}-1\le u(e^A-1)). The final label, which also absorbs the fallback, is simply the earlier failure product.

If (B_j=\sum_{i<j}p_i), survival up to (j) is at most (e^{-B_j}). The pre-group cumulative hazard of the selected label is bounded above by the cumulative hazard before the actual first success (or fallback). The latter has tail at most (e^{-t}): if a stage or fallback with preceding hazard at least (t) exists, reaching the first such stage has that upper bound. Integrating its tail gives moment at most (1/(1-u)). Therefore the normalized selector moment in the label mixture is at most ((1+u)/(1-u)).

For the payload, the moment at scale (W) of the data-degree sum is at most \(\exp(O(kq/W))\): for sufficiently large (k), \(sD_f/W\le1\) pointwise and \(e^x\le1+2x\) there. The fixed number of helpers adds only a bounded factor. Since \(W=\Theta(kq)\) and \(I(F)=\Theta(kq)\), independence in the label mixture yields the claimed absolute exponential moment.

## Scope and review

The standard use of padding to make influence at most logarithmic does not give the maximum-influence or exponential-moment conditions above. The classical [O’Donnell–Wright–Zhou](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf) discussion derives KKL from FEI, a different direction; [Kelman et al.](https://arxiv.org/abs/1911.10579) study low-influence Fourier concentration, and [O’Donnell–Tan](https://arxiv.org/abs/1304.1347) give the composition framework. [Shmalo, Sections 8.3–8.4](https://arxiv.org/html/2610.16069v1#S8.SS3) already gives a full-FEI reduction by a two-cell selector based on a balanced tensor power, and a separate rare-activation reduction preserving the optimal FEI constant. In the two-cell selector each of the two payload bits has influence one half; the construction there does not establish the small maximum influence in our statement. The word regular here concerns comparable coordinate influences, not Shmalo's separate definition of regular Boolean functions. [Shalev](https://arxiv.org/abs/1806.03646) reduces full FEI to classes with extremely small total influence or extremally large entropy; neither reduction simultaneously enforces the balanced logarithmic-influence class and the exponential moment above. The new claim here is the simultaneous normal form, not tensor amplification, selector identities, rare activation, or an assertion of FEI for a new class. Early review is sought on the exponential-moment step and on whether an equivalent normal form is already known.
