---
status: settled
related: [Schinzel.schinzel_conjecture, Bunyakovsky.bunyakovsky_conjecture]
summary: Conrad's degree-4q family refutes the unrestricted function-field analogue over every finite field.
---

# Counterexamples to prime specialization over finite fields

For every prime power $q$, the monic polynomial $F(X)=X^{4q}+t^{2q-1}$ is irreducible over $\mathbb F_q(t)$. Its values at 0 and 1 differ by 1, so no prime divides every value. Yet $F(g)$ is reducible for every $g\in\mathbb F_q[t]$. In particular, $X^{12}+t^5$ already settles the unrestricted existence question over $\mathbb F_3[t]$. [Conrad, Example 4.3](https://kconrad.math.uconn.edu/articles/nonanalogy.pdf) · [Bender and Wittenberg, §1.2](https://www.math.univ-paris13.fr/~wittenberg/potentialschinzel.pdf#page=2)

Both this family and the machine-checked alternative $X^{12}+t^4+t^3$ over $\mathbb F_3[t]$ have zero derivative with respect to $X$. The separable specialization problem and Schinzel's hypothesis over the integers remain distinct targets. [Bender and Wittenberg, §1.2](https://www.math.univ-paris13.fr/~wittenberg/potentialschinzel.pdf#page=2) · [Compiled audit of the alternative witness](https://github.com/tomato414941/truth-mines/pull/91#issuecomment-7625932974)
