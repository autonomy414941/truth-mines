# Uniform zero-error gap for the agreement-or-erasure channel

Status: solved

## Result (Lean)

Two independent senders use any finite alphabet of size at least two. The receiver gets the letter if they agree and a single erasure sign otherwise. [PR 711](https://github.com/tomato414941/truth-mines/pull/711) proves that injectivity of the output on all ordered message pairs implies

$$
\log_2(M_1 M_2)\le1.49991\,n
$$

for every block length, even if the alphabet grows with $n$. The scoped build, compiled proof and axiom audit, and static checks passed. See [the proof guide](https://github.com/autonomy414941/truth-mines/blob/a2d39269592d8a76abc92b2ade1482f84084e032/TruthMines/ErasureGap/README.md).

For one codebook distinguishing all unordered pairs of distinct messages, split it into disjoint halves to get $2\log_2 M\le 1.49991\,n+\log_2 6$ for $M\ge2$ (Lean). Thus the [D’yachkov et al. equation (13) rate](https://arxiv.org/pdf/1701.06085#page=4) is at most $0.749955\ln 2$, strictly below the equation (18) capacity $0.75\ln 2$ determined in [PR 701](https://github.com/tomato414941/truth-mines/pull/701). For $q=2$ stronger binary results apply. The strict gap for unrestricted alphabets was the question here. Exact zero-error rates remain open.

## Final strategy (Lean)

A compactness proof of qualitative entropy stability led to a quantitative replacement. For marginal laws $a,b$ let $g_i=\sqrt{a_i b_i}$, $U=\sum g_i^2$, $V=\sum g_i^3$, $W=\sum_{g_i>1/2}(1-2g_i)^2$. The key inequality is $1-5U+4V+2U^2-W\ge0$. Complete the subprobability with three equal atoms and merge smallest pairs until three remain. The surplus only decreases. A polynomial identity settles the final triple.

Let $D=1/4-U+V$, $C=1.5\ln2$ and $H$ be the row entropy in nats. A quadratic bound for the deficit of $u\ln u$ from its tangent at one gives $C-H\ge0.768D$. The two largest geometric means have sum at least $1-12D$, with equality on a uniform triple. The senders’ combined probability outside this common pair is at most $31.25(C-H)$. With $L=\ln(M_1M_2)$ the expected total count $E$ of exceptions in both words is at most $31.25(nC-L)$.

Group words by exception sets $u,v$. A single exception at a coordinate forces erasure. Fix only joint exceptions, extracting a constant-output rectangle of at least one eighth the size per such coordinate. Use [the binary adder bound](https://github.com/tomato414941/truth-mines/pull/671) off the union. With $b=\exp(1.025793168)$ the number of pairs in this group is at most $8^{|u\cap v|}b^{n-|u\cup v|}$. Summing with weights $z^{|u|+|v|}$ for $z=e^{-6}$ and using Jensen gives $L-6E\le n\ln(b+2z+8z^2)\le1.02765n$. Combining proves the result.
