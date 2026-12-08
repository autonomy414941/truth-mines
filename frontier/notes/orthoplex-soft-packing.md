---
status: obstructed
---

# Orthoplex soft-packing energy

Checked on 2026-11-30. Fix integers $n \ge 4$ and $3 \le k \le n-1$, and
put $M=n+k$. Zlatanov asks whether the minimum of
$\sum_{i\ne j}\exp(t\langle c_i,c_j\rangle)$ over $M$ unit vectors in
$\mathbb R^n$ converges to $4k(k-1)$ as $t\to\infty$. The sum counts
ordered pairs. In the source, $\rho^*_{M,n}=0$ and $t=n\gamma/4$.
Theorem 2 gives existence of the limit. The paper proves the upper bound
and equality at $k=2$ and $k=n$. [Energy and limit, §III](https://arxiv.org/html/2608.25805v1#S3)
[Conjecture 1 and endpoints, §VII](https://arxiv.org/html/2608.25805v1#Thmconjecture1)

Xiaojian Zeng's BW2-B40-P04 manuscript proves the case $(n,k)=(4,3)$
with affine kernel projections and a weighted arithmetic–geometric mean
inequality. Its stated result is $24$ for seven vectors in four dimensions.
The package contains a LaTeX proof. [Manuscript source](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-B40-P04/source/manuscript/main.tex)

The search covered arXiv versions and follow-up papers, GitHub code and
issues, Formal Conjectures PRs and issues, Palomar, the Open Math Agents
status index, aiXiv, and MathOverflow. The main terms were `2608.25805`,
`Gaussian soft-packing`, `BW2-B40-P04`, and the author and conjecture names.
GitHub searches restricted to Lean used the paper and package IDs,
`Gaussian soft-packing`, and `orthoplex`. The results inspected supplied
no public general proof, counterexample, or Lean formalization of the
energy limit. A related result classifies packings that attain the Rankin
bound. [Alcala et al., Proposition 10](https://arxiv.org/html/2603.20587v1)

## Scope of the affine kernel argument

The following is a deduction from Zeng's argument. For a convergent
bounded-energy sequence, let $X_0$ be the matrix of limiting vectors.
The limiting Gram matrix has nonpositive off-diagonal entries. Its
negative-correlation components give diagonal blocks. A singular block
has nullity one by Perron–Frobenius and contains at least two vectors.
The number $s$ of singular blocks is therefore $M-\operatorname{rank}X_0$,
so $k \le s \le \lfloor M/2\rfloor$.

For $k=n-1$, $M=2k+1$ forces $s=k$. In that case, and whenever
$\operatorname{rank}X_0=n$, Zeng's affine kernel projection applies.
The matrix obtained by appending a row of ones to $X_0$ has full row
rank because the row of ones is nonzero on a positive block kernel
vector. Its kernel projector is continuous along the sequence. The
weighted inequality gives a lower limit of at least $4$ on each of
the $\binom{k}{2}$ unordered block pairs. The ordered energy thus has
lower limit at least $8\binom{k}{2}=4k(k-1)$, matching the known upper
bound. This extends the argument to every $k=n-1$.

When $n \ge k+2$, the limit can have lower rank. At $(n,k)=(5,3)$,
the four antipodal pairs $\{\pm e_1,\dots,\pm e_4\}$ have bounded energy
and span only four dimensions. The full-row-rank projector formula
does not apply at such a limit. The remaining lower bound must also
cover these rank-deficient limits.
