---
status: active
summary: Known implications in ClassGroupsAndFields and the scope of the single-prime torsion estimate.
---

# Class groups and number-field counting

## Verified obstructions

Alpöge's Statement 34 gives five bounds at each of two scales. The five-exponential bounds imply all five six-exponential bounds by the published comparison of constants. Two specializations remove further conjuncts with the same constant. For absolute discriminant $D>0$, apply the unramified-outside bound (a) at $m=\operatorname{rad}(D)$, since every prime divisor of $D$ divides $m$. This gives (b) even with $\operatorname{rad}(D)$ in place of $D$. In (d), setting $a=1$ admits every permutation index and gives (c). The three remaining bounds concern ramification, the Malle index, and class-group torsion. [Statement 34 and §XI](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)

For degree two, the upper bound of $2^{|S|+1}$ fields unramified outside a finite set $S$ was recorded in 2015. In the single-prime torsion argument, assuming $0<M\le Y\le\Delta^{1/(2\ell)}$ and $h\ge c\sqrt{\Delta}$ gives $h/M\ge c\Delta^{1/2-1/(2\ell)}$ by division. This estimates the expression at the prescribed cutoff. Determining where actual prime ideal classes collide requires arithmetic input. [Dimitrov on the quadratic count](https://mathoverflow.net/q/195511) · [Ellenberg and Venkatesh, §1.1 and Proposition 1](https://math.stanford.edu/~akshay/research/sch.pdf)

## Known quadratic torsion bounds

Let $A$ be the ordinary ideal class group of a quadratic field of absolute discriminant $D$. Gauss's genus formula gives $|A[2]|\le 2^{\omega(D)-1}$, where $\omega(D)$ counts distinct prime factors. For $q=2^k$, successive squaring gives $|A[q]|\le |A[2]|^k$. This also gives an explicit constant in Statement 34. Put $B=q^{g+1}$. Each prime $p\mid D$ with $p\ge B$ satisfies $q\le p^{1/(g+1)}$. There are at most $B$ smaller primes, so $|A[q]|\le q^B D^{1/(g+1)}$, already within the prescribed five-exponential bound. [Lemmermeyer, Theorem 1](https://arxiv.org/pdf/1309.1071) · [Statement 34, lines 118–135](https://huggingface.co/datasets/nielsr/alpoge-lean-statements/blob/main/statements_only/ClassGroupsAndFields.lean#L118)

For the Brumer–Silverman bound with an unspecified constant, the reduction to prime exponents and the quadratic case at exponent 2 were both known by 2017. The odd-prime equivalence in the Lean proof quantifies over an unspecified constant at each exponent and precision. The separate $2^k$ theorem proves the prescribed constant. [Bhargava et al., introduction](https://arxiv.org/pdf/1701.02458) · [Audited Lean theorems](https://github.com/tomato414941/truth-mines/blob/d68048fc076cb9863e7cb1414e9dd45866a43282/TruthMines/QuadraticClassGroupGenusTorsion/GaussGenusAndTwoPowerTorsion.lean#L933)

## Open hypotheses

The pointwise quadratic $3$-torsion bound at arbitrary positive exponent remains open. The checked signed-discriminant uniqueness and coset-counting lemmas are available for work on a family where the multiplicities of prime ideal classes modulo torsion can be controlled. [Audited Lean sources](https://github.com/tomato414941/truth-mines/tree/6f4930800d46b4d6e169997437ba56ee11a39a84/TruthMines/ClassGroupsMalleFieldCounting) · [Pierce, Counting problems](https://arxiv.org/abs/2206.08351)
