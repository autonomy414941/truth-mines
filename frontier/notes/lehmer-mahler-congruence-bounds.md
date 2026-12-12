---
status: active
related: [lehmer-mahler-measure-problem]
summary: Explicit pure-kernel sharpenings of Jha-Thangadurai (arXiv:2610.33631v1) Mahler measure bounds for r = 2, odd-modulus classes (m, r) in {(7, 3), (7, 6), (9, 8)}, constructive Bilu-free two-class families (improving c_{5,4,2} from (976/975)^(1/3) to (3/2)^(2/3) for d >= 6 and (3/2)^(2/5) for all even d >= 2), and independent-phase single-lift torus barriers.
---

# Lehmer's Mahler Measure Problem under Single and Alternating Coefficient Congruences

This dossier documents pure-kernel Lean 4 advances (`TruthMines/LehmerMahlerCongruenceBounds/`) on
explicit Mahler measure lower bounds for monic, reciprocal, irreducible, non-cyclotomic integer
polynomials under interior-coefficient congruences modulo $m$, sharpening explicit constants at
$r = 2$ and at $(m, r) \in \{(7, 3), (7, 6), (9, 8)\}$, replacing qualitative Bilu-equidistribution
arguments with constructive cyclotomic-cofactor bounds across four infinite two-class families, and
proving exact independent-phase single-auxiliary resultant barriers for Piyush Kumar Jha and
R. Thangadurai, [*On Lehmer's Problem*](https://arxiv.org/abs/2610.33631) (`arXiv:2610.33631v1`,
October 24, 2026).

## Literature checked on 2026-12-12

- [Jha and Thangadurai, October 2026 (`arXiv:2610.33631v1`)](https://arxiv.org/html/2610.33631v1)
  combine effective equidistribution of small algebraic points with the resultant method of
  [Borwein, Dobrowolski, and Mossinghoff, 2007](https://annals.math.princeton.edu/2007/166-2/p02)
  (*Annals of Mathematics* **166**, 347–366) to bound $M(P)$ from below on the single-residue class
  $\mathcal{P}_{m, r}$ ($a_j \equiv r \pmod m$ for $1 \le j \le d - 1$) and the two-class
  alternating family $\mathcal{P}_{m, a, b}$ ($a_{2j+1} \equiv a$, $a_{2j} \equiv b \pmod m$,
  $a \not\equiv b \pmod m$). Their [Theorem 1.2](https://arxiv.org/pdf/2610.33631#page=3) gives
  $(m / 4)^{d/(d+1)}$ for $r = 2, m \ge 5$, $\min\{2, (m / 6)^{d/(d+1)}\}$ ($r = 3, m \ge 7$), and
  $\min\{\rho, (m / 6)^{2/3}\}$ ($r = m - 1, m \ge 7$, $\rho \approx 1.722084$), while Lemma 3.1
  gives $\sqrt{m^2 + 1}/2$ for $r = 0$ and Theorem 2.4 restates the Borwein–Dobrowolski–Mossinghoff
  bound $5^{d/(4(d+1))}$ for odd-coefficient candidates. Their `Theorem 1.3` proves
  $\inf_{P \in \mathcal{P}_{m, a, b}} M(P) > 1$ qualitatively via Bilu's equidistribution theorem
  and establishes a single explicit constant in `Theorem 7.1`:
  $c_{5, 4, 2} \ge (976 / 975)^{1/3} \approx 1.0003417635$.

## Pure-kernel advances in `TruthMines.LehmerMahlerCongruenceBounds`

1. **Two-class sharpening at $(m, a, b) = (5, 4, 2)$ and four Bilu-free infinite families (`AlternatingResidueClassesAndBarriers.lean`)**:
   Proving $(1 - X^2) P(X) \equiv (1 + A X + E X^2) - X^d (E + A X + X^2) \pmod m$ for all even
   $d \ge 2$ whenever $a \equiv A$ and $b \equiv 1 + E \pmod m$, and multiplying at $(5, 4, 2)$
   ($A = -1, E = 1$) by $1 + X$ collapses the auxiliary lift to $(1 + X^3)(1 - X^d)$. Combining
   this collapse with Bernoulli-weighted unit-circle AM-GM factors yields $(3 / 2)^d \le M(P)^{d + 3}$
   for every even $d \ge 2$, proving $M(P) \ge (3 / 2)^{2/3} \approx 1.310371$ for $d \ge 6$,
   $M(P) \ge (3 / 2)^{4/7} \approx 1.260727$ for $d \ge 4$, and $M(P) \ge (3 / 2)^{2/5} \approx 1.176079$
   for all even $d \ge 2$. More generally, constructive Bilu-free bounds $((m + 1) / 4)^d \le M(P)^{d + 3}$
   hold for $(m - 1, 2)$ and $(1, 2)$, and $((m + 1) / 4)^d \le M(P)^{d + 2}$ hold for $(0, 2)$ and
   $(m - 1, 1)$ across all $m \ge 4$.
2. **Capped odd-modulus paired-lift bounds and explicit improvements at $(m, r) \in \{(7, 3), (7, 6), (9, 8)\}$ (`TorusPhaseFactorizationAndPairedSuprema.lean`, `MissingModulusSixAndOddPairedBounds.lean`)**:
   Four-variable sum-of-squares identities on $\mathbb{T}^2$ certify the exact paired-lift supremum
   $12(s - 1)$ (attained at $(z, w) = (1, -1)$) for odd $m = 2s + 1 \ge 7$, together with the torus
   upper bound $\le 25 / 2$ at $m = 5$ and the mod-$3$/mod-$6$ product torus upper bound $\le 9$.
   For odd $m = 2s + 1 \ge 7$ with $B := (m^2 / (12(s - 1)))^{2/5}$, the general theorems give the
   capped disjunctions $M(P) \ge \min(2, B)$ for $r = 3$ and $M(P) \ge \min(17/10, B)$ for
   $r = m - 1$ (the caps are necessary, e.g., $X^2 + 3X + 1 \in \mathcal{P}_{101, 3}$ has
   $M = (3 + \sqrt{5})/2 \approx 2.618 < B \approx 3.131$, and for $m \ge 11$ such as $m = 13, r = 3$,
   $B \approx 1.513 < 1.674$ from Jha–Thangadurai's `Theorem 1.2`). Comparing against all divisor-modulus
   and parity reductions:
   - At $(m, r) \in \{(7, 3), (7, 6)\}$ ($7$ prime, mixed coefficient parity) and $(m, r) = (9, 8)$
     ($8 \equiv 2 \pmod 3$, mixed parity), neither Borwein–Dobrowolski–Mossinghoff (2007) nor
     Lemma 3.1 applies, so $(49 / 24)^{2/5} \approx 1.330392$ at $m = 7$ ($r \in \{3, 6\}$) and
     $(9 / 4)^{2/5} \approx 1.383162$ at $(m, r) = (9, 8)$ strictly improve $(7 / 6)^{2/3} \approx 1.108233$
     and $(3 / 2)^{2/3} \approx 1.310371$.
   - By contrast, at $(m, r) = (9, 3)$, reduction modulo $3$ places $P$ in $\mathcal{P}_{3, 0}$ where
     Jha–Thangadurai Lemma 3.1 already yields $\sqrt{10}/2 \approx 1.581139 > (9 / 4)^{2/5} \approx 1.383162$;
     and at $(m, r) = (6, 5)$, every polynomial has all odd coefficients so Borwein–Dobrowolski–Mossinghoff
     (2007) already gives $5^{d/(4(d+1))}$ ($\ge 5^{1/5} \approx 1.37973$ for $d \ge 4$, and $M \ge 4$ at
     $d = 2$), dominating our alternative mod-$3$/mod-$6$ paired-resultant bound $2^{2/5} \approx 1.319508$.
3. **Improved $r = 2$ and even-modulus bounds (`WeightedCyclotomicCofactors.lean`, `SingleClassTwoAndEvenModuli.lean`)**:
   Upgrades $r = 2$ to $((m + 1) / 4)^{4/5}$ for all $m \ge 4$ and $q^{4/9}$ for all even
   $m = 2q \ge 4$ ($c_{2, 4} \ge 2^{4/9} \approx 1.360790$, $c_{2, 6} \ge 3^{4/9} \approx 1.629448$),
   combining the $d \ge 4$ exponent inequalities $d/(d+1) \ge 4/5$ and $d/(2d+1) \ge 4/9$ with
   separate quadratic candidate elimination at $d = 2$.
4. **Independent-phase single-auxiliary resultant barriers (`AlternatingResidueClassesAndBarriers.lean`)**:
   Proves that every coprime single linear auxiliary lift $(u + u_{\mathrm{lin}} z) + w(v + v_{\mathrm{lin}} z)$
   for $r \in \{3, m - 1\}$ has independent sign-torus maximum $\ge m$ on $z, w \in \{1, -1\}$ for
   all $m \in \{3, 4, 5, 6\}$, and every unmultiplied quadratic lift $U(z) - w V(z)$ at $(5, 4, 2)$
   has three-point triangle sum $\max_{z \in \{1, -1, i\}}(\|U(z)\| + \|V(z)\|) \ge 5$ (without
   excluding evaluation along the coupled curve $w = z^d$).
