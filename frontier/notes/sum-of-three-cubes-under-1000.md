---
status: active
related: [sum-of-three-cubes-under-1000]
summary: Seven cases remain in the Booker–Sutherland search. Local solubility and low-degree polynomial exclusions are already known for all seven.
---

# Sums of three integer cubes below 1000

[Booker and Sutherland, equation (5.1)](https://arxiv.org/pdf/2007.01209#page=14) list exactly $114,390,627,633,732,921,975$ as the remaining positive targets below $1000$. Negating all coordinates covers the negative range. Checking the known triples through $113$ or reducing the signed interval to this list recovers the published boundary.

## Verified obstructions

- [Colliot-Thélène and Wittenberg, introduction](https://www.math.univ-paris13.fr/~wittenberg/troiscubes.pdf) rule out an integral Brauer–Manin obstruction for $k\not\equiv\pm4\pmod 9$. In particular, the equation has solutions modulo every positive integer for each of the seven targets. A sieve can still exclude a proposed pair sum $d=x+y$ by requiring $z^3\equiv k\pmod{|d|}$, as in [Booker and Sutherland, §1](https://arxiv.org/pdf/2007.01209#page=1).
- For these seven constants, Mordell's 1942 bound already requires degree at least five for a nonconstant triple in $\mathbb Q[t]$ with cube sum $k$. See [Sutherland, slides 8–10](https://math.mit.edu/~drew/Mordell2022.pdf#page=8) and the [historical account in Mathematics of Computation](https://www.ams.org/journals/mcom/2007-76-259/S0025-5718-07-01947-3/S0025-5718-07-01947-3.pdf#page=2). The classical families for $a^3$ and $2a^3$ are given in [Choudhry, §1](https://math.colgate.edu/~integers/y26/y26.pdf). None of the seven has either form, since their residues modulo nine are $3$ or $6$.
