# Standalone Verifier: Binary Cyclic Abelian Power Avoidance ($5 \le \mathcal{A}(2) \le 6$)

Independent Python verification suite accompanying `TruthMines/CyclicAbelianPowers`.

## What Is Checked

- **Lower bound $\mathcal{A}(2) \ge 5$**: exhaustive check of all $2^8 = 256$ binary words of
  length $8$ confirming that none avoids abelian $4$-powers cyclically (OEIS `A334831`).
- **Morphism discrepancy certificates**: verifies all factor discrepancy bounds on the $850$-bit
  two-block cover word $\tau^4(0)\tau^4(0)\tau^4(1)\tau^4(1)\tau^4(0)$ for
  $\tau(0) = 0100, \tau(1) = 011$.
- **Small lengths ($1 \le n \le 279$)**: constructs all $279$ explicit witness words and checks
  cyclic abelian $6$-power avoidance across all periods $1 \le m \le \lfloor n / 2 \rfloor$ and all
  cyclic start indices $0 \le \mathrm{st} < n$ (with full-period cross-checks $1 \le m < n$ for
  $1 \le n \le 40$).
- **Universal asymptotic certificates ($n \ge 280$)**: verifies factor counts on the $3075$-bit
  two-block cover word $\tau^5(0)\tau^5(0)\tau^5(1)\tau^5(1)\tau^5(0)$, Seam-1 and Seam-2 linear
  avoidance up to period $28$, synthetic midpoint cyclic avoidance across the $14$ reduced periods,
  and non-disjoint shift-mask intersections across all four parity modes of
  $(n \bmod 2, \lfloor n / 2 \rfloor \bmod 2)$.
- **End-to-end full-word spot checks ($280 \le n \le 360$)**: selects a certified shift $s_n < 24$,
  builds the full length-$n$ word from $\tau^7(0)$, and directly verifies cyclic abelian $6$-power
  avoidance across all periods and starts.

## Running

```bash
python3 -E -B -O experiments/cyclic-abelian-powers/verify_cyclic_abelian_powers.py
python3 -E -B -m unittest discover -s experiments/cyclic-abelian-powers -v
```
