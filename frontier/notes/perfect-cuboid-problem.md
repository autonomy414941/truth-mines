---
status: active
related: [perfect-cuboid-problem]
summary: Classical divisibility and diagonal exclusions leave the existence question open. The four congruences admit primitive witnesses for every modulus.
---

# Perfect cuboids

[Roberts, Theorems 1–3 and introduction](https://www.austms.org.au/wp-content/uploads/Gazette/2010/Mar10/TechPaperRoberts.pdf) gives the edge divisibilities yielding $2^6 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 19 = 12{,}640{,}320 \mid abc$. Every prime dividing the space diagonal of a primitive solution is $1 \bmod 4$. [Korec, Theorem 5.1](https://dml.cz/bitstream/handle/10338.dmlcz/132903/MathSlov_42-1992-5_4.pdf) excludes both prime powers and products of two primes as space diagonals.

[Leech, equation (1) and the argument following (2)](https://doi.org/10.4153/CMB-1981-058-1) gives Saunderson's family and the identity $g^2=w^2(w^4+16u^2v^2)$ for $u^2+v^2=w^2$. Both this family and its derived bricks with edges $(bc,ac,ab)$ have already been excluded.

## Verified obstructions

- The four square congruences alone admit positive witnesses for every modulus, as in the [existing Lean proof](https://github.com/yachi/lean-playground/blob/main/LeanPlayground/PerfectCuboid/Contradiction.lean). For any $m>0$, the edges $(1,3m,4m)$ also give a unit first edge and an exact Pythagorean face.

$$
(a,b,c)=(1,3m,4m),\qquad (d_{ab},d_{ac},d_{bc},g)=(1,1,5m,1).
$$

The last two edges vanish modulo $m$. Taking $m=p^k$ allows the edges to vary with $k$. This explains why solvability at each precision leaves room for sieves that exploit additional global conditions on a fixed candidate.
