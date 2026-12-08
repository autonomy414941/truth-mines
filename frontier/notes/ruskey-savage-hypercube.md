---
status: obstructed
---

# Ruskey–Savage conjecture (hypercube matching extension)

Checked on 2026-12-05 (GATE HOLD; independent blind review by Claude Opus 5.5 confirmed the scope and replay boundary of external sources). For $d \ge 2$, the Ruskey–Savage conjecture (F. Ruskey and C. D. Savage, 1993) asks whether every matching $M$ in the $d$-dimensional hypercube graph $Q_d$ extends to a Hamiltonian cycle of $Q_d$.

## Current frontier

- **Perfect matchings and $d \le 5$:** J. Fink (*J. Combin. Theory Ser. B* 97(6), 2007, 1074–1076) proved every perfect matching in $Q_d$ ($d \ge 2$) extends to a Hamiltonian cycle and settled all matchings for $d \le 4$. F. Wang and W. Zhao (*Discuss. Math. Graph Theory* 38(4), 2018, 953–967) settled all matchings in $Q_5$.
- **Universal cycle-fraction bound:** J. Fink and T. Mütze (`arXiv:2401.01769v2`, Theorem 6) proved every matching in $Q_d$ ($d \ge 2$) extends to a cycle visiting at least a $2/3$-fraction of all vertices (retaining $2d/(3d-1)$ for maximal matchings in fixed dimension $d$).
- **Directional lifting:** J. Fink and V. Hotmar (`arXiv:2501.19029v1`, Conjecture 2 and Theorem 5) proved every matching of $Q_n$ spanning at most $d = 5$ coordinate directions extends to a Hamiltonian cycle, and gave a general lifting theorem for $n \ge d \ge 2$ conditional on the prescribed-endpoint path property $P_d$ in $Q_d$.
- **Public MathRSI $Q_6$, $Q_7$, and 6-direction claims (Nov 2026, provisional):** `lisresearchgroup/math-rsi` ([pinned case study](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ruskey-savage-q7/README.md)) publicly reports full $Q_6$, full $Q_7$ (accepted internally on 2026-11-19 as `sound-modulo-imports / same-family / provisional`, awaiting external peer review, no Lean formalization), and a $P_6$-based six-direction lift via Fink–Hotmar Theorem 5.
  - **Public replay gap in MathRSI:** The $Q_6$ archive preserves an A10 rank replay (1,024 forests, 1,048,576 connectivity bits, rank 1,024). The $Q_7$ archive preserves an E38 replay ruling out inclusion-maximal 45-edge matchings (35,360 single faces and 18,237,120 ordered face pairs), while the $\ge 46$-edge extension theorem E36 omits 439 of 1,182 author-bound items from the lightweight public archive ([Q7 replay scope](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/plugins/hypercube-hamilton/archive/q7-closure/README.md)).
- **Asymptotic near-perfect regime:** `emzeay/near-perfect-hypercube-matchings` ([pinned tree](https://github.com/emzeay/near-perfect-hypercube-matchings/tree/c6a4061ac98329ce18a500118fdb699ad3ad3407)) treats an asymptotic near-perfect regime with documented Lean literature assumptions.
- **Open targets outside checked external packages:** the prescribed-endpoint path theorem $P_7$ (which lifts to 7 directions via Fink–Hotmar), full $Q_8$ coverage, an independent end-to-end verification of $Q_6$/$Q_7$, or improving the universal cycle fraction strictly above $2/3$.

## Verified obstructions for naive finite approaches

- **Raw $Q_8$ matching census exceeds $7.14 \times 10^{12}$ orbits.** In $Q_8$ (coordinates $0,\ldots,7$), starting from the direction-$0$ perfect matching and flipping along the alternating path of directions $(0,1,0,2,0,3,0,4,0,5,0,6,0)$ from $0$ leaves nonadjacent holes $0$ and $h = e_0+\cdots+e_6$ (an inclusion-maximal 127-edge matching). Partitioning $Q_8$ into 64 $(0,1)$-squares, 6 meet the path and 2 meet the direction-$7$ switch on $e_3 + \operatorname{span}(e_0, e_7)$; independently toggling direction $0$ vs. direction $1$ on each of the remaining 56 squares yields $2^{56}$ distinct inclusion-maximal 127-edge matchings using all 8 directions with the same two holes $\{0, h\}$. Since the automorphism stabilizer of $\{0, h\}$ has order $2 \cdot 7!$, these occupy at least $\lceil 2^{56} / (2 \cdot 7!) \rceil = 7{,}148{,}570{,}837{,}097$ orbits. Any viable attack at $d \ge 8$ (or $P_7$) must operate on structural/cut-connectivity reductions rather than raw matching enumeration.
