---
status: obstructed
---

# Functional IPS bounds for symmetric subset sum and Boolean CNFs

## Verified obstructions

- For the subset-sum axiom $\sum_i x_i-\beta$, assume the field has characteristic zero or greater than $n$ and $\beta\notin\{0,\ldots,n\}$. Forbes, Shpilka, Tzameret and Wigderson compute the unique multilinear inverse on the Boolean cube. The coefficient of each squarefree monomial is nonzero. Corollary B.3 gives at least $2^n$ monomials even for an arbitrary polynomial representative of the inverse. Full multilinear support therefore attains an existing bound. [Appendix B](https://arxiv.org/pdf/1606.05050#page=77)
- For an unsatisfiable CNF, let $f_j$ indicate that clause $j$ is violated. At every Boolean point some $f_j$ equals one, so $1-\prod_j(1-f_j)$ equals one there. Hakoniemi, Limaye and Tzameret use this product in their functional lower-bound barrier. Telescoping the product supplies explicit prefix multipliers over any commutative ring. A claim about simultaneous circuit size and depth also needs a circuit model, a fan-in convention and a resource bound for computing those multipliers. [Section 7, equation (65.3)](https://arxiv.org/pdf/2412.20114#page=59)
