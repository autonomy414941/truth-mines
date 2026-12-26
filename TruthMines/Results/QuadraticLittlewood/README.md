# Quadratic Littlewood Approximation for Eventually-Recurrent Numbers in `Bad`

The Results entry points in `TruthMines.Results.QuadraticLittlewood` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

In *On the Littlewood conjecture in simultaneous Diophantine approximation*, *J. London Math. Soc.* **73** (2006), 355–366, Section 5, **Question 2 (p. 365)** (see also Yann Bugeaud, *Publ. Math. Besançon Algèbre Théorie Nr.* **2014/1** (2014), 5–18), Boris Adamczewski and Yann Bugeaud asked whether the elementary quadratic lower bound $q^2 \|q\alpha\| \|q\beta\| \ge c(\alpha, \beta) > 0$ on the set $\mathbf{Bad}$ of badly approximable real numbers is attained up to a constant factor for every $\alpha \in \mathbf{Bad}$:

> **Question 2 (Adamczewski–Bugeaud, 2006).** *Given $\alpha \in \mathbf{Bad}$, is there any $\mathbb{Q}$-linearly independent $\beta \in \mathbf{Bad}$ so that*
> $$\liminf_{q \to +\infty} q^2 \cdot \|q \alpha\| \cdot \|q \beta\| < +\infty\text{?}$$

In their **Theorem 6 (p. 365)**, Adamczewski and Bugeaud answered Question 2 affirmatively in the special case where $\alpha \in \mathbf{Bad}$ is non-quadratic and its continued fraction expansion begins with infinitely many palindromes, using invertible rational homographies $\beta = (A\alpha + B)/(C\alpha + D)$ (`IsRationalHomographyOf α β`), and noted: *"Apart from this partial result, we do not know the answer to Question 2."*

This package resolves Question 2 affirmatively—with **continuum-many non-homographic witnesses**—whenever *some tail* of the continued fraction expansion of a non-quadratic $\alpha \in \mathbf{Bad}$ is recurrent (`IsEventuallyRecurrentCF α`), while leaving open the remaining case where no tail of the continued fraction of $\alpha$ is recurrent.

## Main result (`RecurrentReversalTree.lean`)

Let $d = \mathrm{gaussD}(\alpha - \lfloor \alpha \rfloor) : \mathbb{N} \to \mathbb{Z}$ denote the canonical partial-quotient sequence of the fractional part of an irrational $\alpha$. We say that $\alpha$ has an *eventually recurrent* continued fraction (`IsEventuallyRecurrentCF α`) if there exists a tail offset $c \in \mathbb{N}$ such that every finite prefix of the shifted tail $w(n) = d(c + n)$ reappears at arbitrarily large shifts (`IsRecurrentSeq w`). Requiring recurrence only of *some tail* strictly contains the palindromic-prefix class of Theorem 6 and covers all integer or finite-prefix modifications of non-quadratic uniformly recurrent / minimal-subshift expansions over a bounded alphabet (such as Sturmian and primitive-morphic continued fractions, including asymmetric subshifts with no large palindromes).

**Theorem (`question2_affirmative_of_eventuallyRecurrentCF` and `question2_eventuallyRecurrent_continuum`).** Let $\alpha \in \mathbf{Bad}$ (`IsBadlyApproximable α`) be non-quadratic (`Nonquadratic α`), and suppose the tail $w(n) = d(c + n)$ is recurrent with partial-quotient bound $M$ (`Alphabet w M`). Let $q_c(\alpha) = \mathrm{word}\,d\,0\,c\,0\,0$ be the $c$-th continuant denominator of $\alpha - \lfloor \alpha \rfloor$. Then the set of real numbers $\beta \in (0, 1)$ satisfying simultaneously:

1. $\beta \in \mathbf{Bad}$ (`IsBadlyApproximable β`) with partial quotients bounded by the **same** tail bound $M$ (`Alphabet (gaussD (β - ⌊β⌋)) M`),
2. $1, \alpha, \beta$ are linearly independent over $\mathbb{Q}$ (`LinearIndependent ℚ ![1, α, β]`),
3. $\beta$ does not lie in the $\mathrm{PGL}_2(\mathbb{Q})$-orbit of $\alpha$ (`¬ IsRationalHomographyOf α β`), and
4. $q^2 \|q \alpha\| \|q \beta\| \le 8\,q_c(\alpha)^2$ for infinitely many $q \ge 1$ (a bound depending only on $\alpha$ via its recurrent tail offset $c$, improving to $\le 1$ when $c = 0$ via `cantorVal_quadraticLittlewood_le_one`), hence `QuadraticLittlewoodBounded α β` (and therefore `LittlewoodPair α β`),

has cardinality **`Cardinal.continuum`** ($2^{\aleph_0}$).

### Proof outline

1. **Morse–Hedlund left-branching (`recurrent_not_periodic_branching`).** Reusing Lagrange's criterion (`TruthMines.Results.ContinuedFractions.Lagrange` (`nonquadratic_iff`)), non-quadraticity of $\alpha$ implies that $d$ and its shifted tail $w$ are not ultimately periodic (`not_ultimatelyPeriodic_shift`). Consequently, every finite prefix $w[0..L)$ admits two occurrences at indices $j_0, j_1 \ge 1$ whose reversed prefixes $w[0..j_0)^{\mathrm{rev}}$ and $w[0..j_1)^{\mathrm{rev}}$ diverge before $\min(j_0, j_1)$ (without inserting out-of-alphabet separator digits).
2. **Alphabet-preserving Cantor embedding (`cantorVal`, `cantorVal_injective`).** Iterating this binary split along $\omega \in \{0, 1\}^{\mathbb{N}}$ produces an injective map $\omega \mapsto \beta_\omega = \mathrm{cantorVal}(\omega) \in (0, 1) \cap \mathbf{Bad}$ whose partial quotients are drawn exclusively from the letters of $w$ (preserving the bound $M$).
3. **Continuant reversal alignment (`cantorVal_quadraticLittlewood_eventuallyRecurrent`).** At each tree depth $k$ with matched reversed prefix length $L = \mathrm{cantorLen}(\omega, k)$, transposition $M(w_0 \dots w_{L-1})^{\top} = M(w_{L-1} \dots w_0)$ (`word_rev_eq_transpose`, `center_rev_eq_ratio`) equates the $L$-th convergent denominator of $\beta_\omega$ with the tail continuant $q_L(w)$, so $|\beta_\omega - q_{L-1}(w)/q_L(w)| \le 2 / q_L(w)^2$. Evaluating at the full convergent denominator $Q = q_{c + L}(\alpha)$ of $\alpha - \lfloor \alpha \rfloor$ gives $\|Q \alpha\| \le 1 / Q$ and $\|Q \beta_\omega\| \le 2 Q / q_L(w)^2$; combined with two-sided continuant submultiplicativity $Q \le 2\,q_c(\alpha)\,q_L(w)$ (`word_00_add_le_two_mul`), this yields $Q^2 \|Q \alpha\| \|Q \beta_\omega\| \le 2 Q^2 / q_L(w)^2 \le 8\,q_c(\alpha)^2$.
4. **Countable orbit subtraction (`countable_dependent_or_homography`).** Both the rational affine span $\{r + s\alpha : r, s \in \mathbb{Q}\}$ and the rational-homography orbit $\mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ are countable, so removing their union from the continuum image $\mathrm{range}(\mathrm{cantorVal})$ leaves `Cardinal.continuum` witnesses.

## Module structure

| File | Role |
| --- | --- |
| [Foundations.lean](Foundations.lean) | Supporting definitions (`IsBadlyApproximable`, `QuadraticLittlewoodBounded`, `IsRationalHomographyOf`), elementary supporting lemmas (`IsBadlyApproximable.quadratic_floor`, `QuadraticLittlewoodBounded.littlewoodPair`), Gauss-map equivalence between `IsBadlyApproximable` and bounded partial quotients (reusing `TruthMines.Results.ContinuedFractions.Lagrange`), and continuant reversal transpose identities. |
| [Statement.lean](Statement.lean) | Public definitions (`IsBadlyApproximable`, `QuadraticLittlewoodBounded`, `IsRationalHomographyOf`) and `Claim.*` statements. |
| [Solution.lean](Solution.lean) | Public theorem proofs discharging `TruthMines.Results.QuadraticLittlewood.Claim`. |
| [RecurrentReversalTree.lean](RecurrentReversalTree.lean) | Morse–Hedlund prefix-branching lemma, binary Cantor tree `cantorVal`, countable orbit exclusion, and the main Question 2 theorems (`question2_affirmative_of_eventuallyRecurrentCF`, `question2_eventuallyRecurrent_continuum`). |

## Verification

From the repository root:

```sh
lake build TruthMines.Results.QuadraticLittlewood.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Results/QuadraticLittlewood/Statement.lean \
  TruthMines/Results/QuadraticLittlewood/Foundations.lean \
  TruthMines/Results/QuadraticLittlewood/RecurrentReversalTree.lean \
  TruthMines/Results/QuadraticLittlewood/Solution.lean
```

## References

- Boris Adamczewski and Yann Bugeaud, *On the Littlewood conjecture in simultaneous Diophantine approximation*, *J. London Math. Soc.* **73** (2006), 355–366 (Question 2, p. 365).
- Yann Bugeaud, *Around the Littlewood conjecture in Diophantine approximation*, *Publ. Math. Besançon Algèbre Théorie Nr.* **2014/1** (2014), 5–18.
