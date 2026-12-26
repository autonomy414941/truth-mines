# Prescribing critical-line failures among all Dirichlet twists

[Statement](Statement.lean) · [Proof](Solution.lean) ·
[Paper](../../../papers/twist-patterns/main.tex)

Fix **any subset** of the real primitive Dirichlet characters, including
the option of selecting only the trivial character. One can choose
a single system of degree-40 Euler factors with the following properties.

* At every prime the forty parameters are distinct, of modulus one,
  with product one. Twisting uses the usual values $\chi(p)$ at all
  primes, including zeros at ramified primes. The diagonal sum
  $\sum_p |t_p+v_p|^2/p$ converges.
* For **every** primitive character, real or complex, the completion
  is entire of order at most one, bounded in vertical strips and
  satisfies conjugation and the functional equation. The conductor is
  $q_\chi^{40}$, the phase is $(\tau(\chi)/\sqrt{q_\chi})^{40}$ and
  the twenty complex gamma shifts are $L+1/2,\ldots,L+39/2$.
* Exactly the selected twists have zeros off the critical line.
  Each has just two, both simple, at $1/2\pm a_\chi$. In a real twist
  the central order is zero when selected and two otherwise.

The theorem `TruthMines.Results.TwistPatterns.twistPatterns` allows
independent choices $0<a_\chi\le c/q_\chi^4$ on the selected set.
The same $c>0$ and lower bound on $L$ work for all choices, even
infinite ones. Set $a_\chi=0$ elsewhere. The Euler product identity
already holds for $\Re s>2/3$.

## What this rules out

The [Selberg-class GRH formulation, p. 2](https://arxiv.org/abs/1511.04603)
has already been disproved. The examples here also satisfy the tempered
balanced analytic axioms of [Farmer–Pitale–Ryan–Schmidt, §2.1](https://arxiv.org/abs/1711.10375)
and the joint constraints across all primitive twists.

The analytic hypotheses on the character twists in the converse
problem of Piatetski-Shapiro
([Cogdell–Piatetski-Shapiro, p. 166](https://www.numdam.org/item/PMIHES_1994__79__157_0/))
do not suffice even to force the critical-line property of the
untwisted function. The obstruction persists if one adds that all
nontrivial primitive twists have this property. The paper explains the
local interpretation of the displayed factors and the reduction of
continuous norm twists to translations. Lean proves the analytic
statement with literal Euler factors, characters, gamma factors and
Gauss sums. It requires no automorphy hypothesis. The examples have
small prime traces and lack the cuspidal Rankin–Selberg pole. GRH for
cuspidal automorphic representations remains open in general.

## The joint prescription

[Gu–Iskander, Theorems 1.4 and 11.1, Corollary 13.2](https://hexagonmath.org/abs/2612.02573v5)
construct systems with nice character twists whose completed functions
all satisfy RH. Theorem 11.1 even gives bounded diagonal sums. The
other constructions violating RH in Theorems 1.3 and 6.8 do not give
the simultaneous twist identities used here.
[Henriksson, Theorem 1](https://doi.org/10.5281/zenodo.25388183)
prescribes orders at finitely many points in the Selberg class, leaving
other zeros unrestricted.

Moving just the trivial character by $d>0$ requires a term
$p^{-1/2}(1-p^d)$, outside the $O(1/p)$ input bound of their
Proposition 10.1. The linear term of the Euler logarithm has poles after
differentiation. The diagonal residue of the character kernel singles
out each twist independently. Subtract its contribution before running
the contraction. On exponentiating, it supplies a factor
$(z-a_\chi)/z$ in one block and $(z+a_\chi)/z$ in the other, where
$z=s-1/2$. The two auxiliary central zeros remove the denominators.
Only the product needs the final functional equation.

* [Kernel](Kernel/Dirichlet.lean) uses the pole-free logarithmic
  derivative bound from `TruthMines.Core` for characters at product
  moduli. [Polar](Polar/Correction.lean) evaluates the correction and
  controls the sum over all conductors.
* [Reflection](Reflection/EulerIdentity.lean) keeps the polar part out
  of the fixed point and restores it in the Euler identity.
  [Arch](Arch/Construction.lean) proves the uniform contraction
  estimates in both blocks.
* [Realization](Polar/Realization.lean) and [Pair](Polar/Pair.lean)
  implement the signed displacements and determine the full off-line
  divisor. [Local](Local/Euler.lean) identifies the Euler product.
  [Growth](Growth/Bounds.lean) gives the global estimates.

## Source attribution

Files bearing Apache-2.0 headers adapt portions of Qiyuan Gu and
Jonas Iskander's
[Lean development at `bee3461a`](https://github.com/FireflySentinel/selberg-class-counterexamples/tree/bee3461a86a2bd7780a54873a5a3b2cc907bcce2/lean).
The headers record the source files and modifications. The accompanying
[Apache License 2.0](LICENSE) covers those files. In particular the
reflection argument is based on their construction. The extended
reflection identity, signed shifts and their simultaneous realization
are proved in this package. No additional Lake dependency is required.

[Finite diagnostics](../../../papers/twist-patterns/check.py) check
Gauss phases, diagonal selection, the root separation, all subsets
of twelve real characters and the orientation of the pole integrals.
They use the Python standard library and play no role in the proof.
