---
status: active
related: [riemann-hypothesis-grh]
summary: The Montgomery–Taylor optimum for the simple-zero bound obtained by discarding off-diagonal pairs is known exactly.
---

# Montgomery's bandlimited simple-zero bound

[Cheer and Goldston (1993), pp. 367–368, equations (9)–(12)](https://www.ams.org/journals/proc/1993-118-02/S0002-9939-1993-1132849-0/S0002-9939-1993-1132849-0.pdf)
report the Montgomery–Taylor solution. For even nonnegative integrable kernels
with $g(0)=1$ and Fourier support in $[-1,1]$, the minimum is

$$
\min_g \left(\widehat g(0)+2\int_0^1 \alpha\widehat g(\alpha)\,d\alpha\right)
=\frac12+\frac1{\sqrt2}\cot\left(\frac1{\sqrt2}\right)
\approx 1.327499296.
$$

The extremizer uses the autocorrelation of a cosine on $[-1/2,1/2]$.
Thus the RH argument that discards all off-diagonal pairs gives at best
a simple-zero lower bound of about $0.672500704$. Improving on the Fejér
baseline of $2/3$ alone does not improve this bound. Equations (13)–(14)
show where a quantitative lower bound on the discarded pairs enters.

For comparisons with [Goldston, Lee, Schettler and Suriajaya, §4](https://arxiv.org/pdf/2503.15449),
their pair correlation conjecture counts all nontrivial zeros with normalized
differences in $(0,\lambda]$. Testing only fixed intervals bounded away from
zero can miss mass approaching zero. Restricting the count to critical-line
zeros also changes the hypothesis unless the omitted pairs are controlled.
