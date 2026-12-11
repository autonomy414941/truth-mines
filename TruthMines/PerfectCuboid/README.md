# The Perfect Cuboid / Euler Brick Problem

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the **Perfect Cuboid Problem** (Euler, 1719) under `TruthMines/PerfectCuboid/`.

## Problem Statement

An **Euler brick** is a rectangular parallelepiped with positive integer edges $(a, b, c)$ whose three face diagonals $\sqrt{a^2 + b^2}$, $\sqrt{a^2 + c^2}$, and $\sqrt{b^2 + c^2}$ are integers. A **perfect cuboid** is an Euler brick whose space diagonal $\sqrt{a^2 + b^2 + c^2}$ is also an integer. Whether any perfect cuboid exists remains one of the oldest open problems in Diophantine geometry.

## Verified Main Results

1. **Non-Weakening Rational-to-Primitive Equivalence & Duality (`Defs.lean`)**:
   - `exists_rationalPerfectCuboid_iff_primitive`: proves that a rational perfect cuboid $(x, y, z) \in \mathbb{Q}_{>0}^3$ exists if and only if a primitive integer perfect cuboid $(\gcd(a, b, c) = 1)$ exists.
   - `isEulerBrick_reciprocal_dual`: proves Euler's reciprocal duality $(a, b, c) \mapsto (bc, ac, ab)$ preserves Euler bricks.
   - `halcke_euler_brick` & `euler_face_cuboid`: certifies Halcke's smallest primitive Euler brick $(44, 117, 240)$ and Euler's almost-perfect face cuboid $(104, 153, 672)$.

2. **Complete Prime-Power Divisibility & Space-Diagonal Congruence Bounds (`ModularDivisibilityAndSizeBounds.lean`)**:
   - `two_adic_of_primitive_eulerBrick` & `three_adic_of_eulerBrick`: proves $64 \mid abc$ (one odd edge, one divisible by $4$, one divisible by $16$) and $27 \mid abc$ (two edges divisible by $3$, at least one by $9$).
   - `odd_prime_divisibilities_of_isPerfectCuboid`: proves $5 \mid abc$, $7 \mid abc$, $11 \mid abc$, and $19 \mid abc$.
   - `prime_dvd_spaceDiagonal_mod_four`: proves Roberts' (2010) theorem that every prime $p$ dividing the space diagonal $g$ of a primitive perfect cuboid satisfies $p \equiv 1 \pmod 4$.
   - `edge_product_divisibility_and_bound`: combines all coprime prime-power obstructions to prove $12{,}640{,}320 \mid abc$ and $abc \ge 12{,}640{,}320$.

3. **Infinite Euler-Brick Families & Korec's Prime-Power Barrier (`InfiniteFamilyRefutations.lean`)**:
   - `not_isEulerBrick_of_eq_ab` / `_ac` / `_bc`: proves no Euler brick has two equal edges.
   - `isEulerBrick_saundersonEdges` & `infinitely_many_eulerBricks`: proves Saunderson's parametric Euler brick construction and exhibits an explicit infinite family with space-diagonal reduction $g^2 = w^2 ((w^2)^2 + (4uv)^2)$.
   - `spaceDiagonal_not_prime_power`: proves Korec's theorem that the space diagonal $g$ of a primitive perfect cuboid can never be a prime power $p^k$ ($k \ge 1$), via an elementary $\mathbb{Z}$-algebra uniqueness theorem for primitive sums of two squares dividing $p^n$.

4. **Universal $p$-adic / Finite-Modulus Local-Solvability Barrier (`LocalGlobalAndModularBarriers.lean`)**:
   - `local_solvability_all_prime_powers`: proves via explicit Hensel lifting (`p = 2` from $\bmod 8$ and odd primes `p` from $\bmod p$) that for **every** prime $p$ and **every** $k \ge 1$, the perfect cuboid system admits a locally primitive solution modulo $p^k$ ($\neg (p \mid a)$ and $b^2 + c^2 = d_{bc}^2$ identically in $\mathbb{N}$), establishing that no single-prime congruence obstruction can refute `ExistsPerfectCuboid`.

5. **Frontier Registration (`Questions.lean`)**:
   - Registers `PerfectCuboidOpenQuestion` and five settled `@[open_question]` theorems verified by `#frontier`.
