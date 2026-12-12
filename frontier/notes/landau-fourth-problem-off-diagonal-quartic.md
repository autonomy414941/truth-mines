---
status: settled
related: [landau-fourth-problem]
summary: The coefficient correction in the off-diagonal quartic of Grimmelt and Merikoski was identified in August 2026.
---

# The off-diagonal quartic in the quadratic prime-factor estimate

In the proof of Proposition 4.1, Grimmelt and Merikoski take the cross product $u$ of the coefficient triples of two binary quadratic forms. Equation (4.1) gives $u$ proportional modulo $q$ to $(c^2,2cd,d^2)$. Thus $q$ divides $u_2^2-4u_1u_3$. The printed quartic has coefficient $2$. Pith's August 2026 AI review identifies this error and gives the corrected coefficient in its first major objection. [Grimmelt and Merikoski, §4.1.2, pp. 12–13](https://arxiv.org/pdf/2505.00493v2#page=12) · [Pith review](https://pith.science/paper/2505.00493)

For example, the triples $(1,0,1)$ and $(2,1,1)$ both have determinant $1$. At $(c,d)=(1,2)$ the forms take the values $5$ and $10$, so the common congruence holds modulo $5$. Their cross product is $(-1,1,1)$. The printed quartic evaluates to $3$ and the corrected quartic to $5$. With this correction, the off-diagonal sum in the paper counts moduli dividing a nonzero integer. [Compiled Lean witness](https://github.com/tomato414941/truth-mines/pull/77) · [Grimmelt and Merikoski, §4.1.2](https://arxiv.org/pdf/2505.00493v2#page=13)
