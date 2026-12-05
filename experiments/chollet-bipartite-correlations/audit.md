# Independent checks

The proof, a statement-only derivation, the independent verifier, and the manuscript review were kept separate. Each external review used a fresh Claude Opus 5.5 session. The derivation and verifier sessions had no access to the manuscript, the original verifier, or one another's outputs.

## Statement-only derivation

Starting with the theorem alone, the reviewer partitioned the terms of the block permanent by the equally large sets of moved vertices on the two sides. The result is
$$
 P=\sum_{|S|=|T|}|\operatorname{per}X_{S,T}|^2,\qquad
 Q=\sum_{|S|=|T|}(\operatorname{per}Y_{S,T})^2,\quad Y_{ij}=|X_{ij}|^2 .
$$
Both sums include the empty minor. This approach recovered the inequality for at most two vertices on the smaller side. The reviewer did not obtain the all-width inequality from the statement alone.

The same derivation supplied a negative control for comparing corresponding minors. For
$$
 X=\frac1{25}\begin{pmatrix}15&15\\15&-12+9i\end{pmatrix}
$$
the contraction defect $I-X^*X$ has diagonal entries $7/25$ and determinant $83/3125>0$. The difference $|\operatorname{per}X|^2-(\operatorname{per}Y)^2=-5994/390625$ is negative. The full sums have the opposite ordering, with $P=7787/3125$ and $Q=619369/390625$. The main verifier checks all four rational values.

Using the minor sums separately on the dense six-by-seven example in the main verifier gives
$$
 P=\frac{38098622493376}{1235829214375},\qquad
 Q=\frac{9661091506094721135775424}{2138183385943821589296875}.
$$
These agree with the full permanents computed by subset recursion.

## Independent implementation

A separate reviewer received the theorem and a request for executable exact checks. The resulting [verifier](independent.py) computes each permanent both as a sum over permutations and as a sum of products of subpermanents. It tests positive semidefiniteness by elimination and by all principal minors. It certifies the logarithmic gap by an upper Taylor bound for the exponential with rational remainder. Only comments were edited after receipt.

Under optimized Python the verifier passed 633 positive checks and rejected all 10 deliberately false claims. The logarithmic bound held on 47 exact contractions, including three equality cases and 23 examples with a nonreal four-cycle product. The controls include dropping conjugation, omitting the diagonal normalization, replacing the constant by one, and removing positive semidefiniteness.

As a sensitivity check, two temporary edits were run separately. Removing the factor two from the second factorial moment failed the occupation test. Conjugating just the first row factor in the independent permutation sum failed the comparison with direct block permanents. Each modified verifier exited with status one under optimized Python.

## Manuscript-blind reconstruction

A fourth session received the theorem, the proposed use of factorial polynomial norms and independent neighbor choices, and the price $t=17/12$. It received neither the manuscript nor the intermediate bounds. It recovered the two factorial moments, the integer logarithmic minorant, the row product, the constant $1/648$, and the equality classification for every rectangular size, including singular Gram matrices.

Its cycle argument independently conditions on all right choices. Write $u=t-1$. An active left vertex choosing $j$ receives factor $2$ if $j$ points back to it, $t$ if $j$ points elsewhere, and $1$ if $j$ has no outgoing edge. The product covers $2$ per cycle. For a nonempty set $S$ of left vertices choosing the same right endpoint in the product expansion, let $b=\sum_{i\in S}y_{ij}$ and $c=\sum_i y_{ij}$. The expected product of the factor increments at that endpoint is
$$
 u^{|S|-1}b+u^{|S|}(c-b)
 \le \prod_{i\in S}\bigl(u+(1-u)y_{ij}\bigr).
$$
Indeed $c\le1$, and the constant and linear terms in the product already cover the left side. Independence across right endpoints gives the row product in Lemma 2. The reviewer reported a complete proof.

## Manuscript review

A further reviewer received the manuscript and audited both permanent estimates, the scalar comparison, the equality cases, and the distinction between the strong and ordinary permanent inequalities. The verdict was **ACCEPT** on mathematical content. The reviewer requested clearer wording on zero diagonals, factorial moments, and which inequalities the cited papers prove. The final text incorporates these changes. The theorem numbers and scopes were checked against the primary sources separately.
