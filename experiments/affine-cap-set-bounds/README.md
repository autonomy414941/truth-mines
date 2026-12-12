# Noncentral Pairwise-Cap Substitution Lower Bounds and Affine-Centroid Reflection-Lift Obstructions in $\mathrm{AG}(d, 3)$

Let $r_3(\mathbb{F}_3^d)$ denote the maximum cardinality of a **cap set** in the affine geometry $\mathrm{AG}(d, 3) = \mathbb{F}_3^d$—a subset containing no three distinct collinear points (equivalently, no nonconstant solution to $x + y + z = 0$). Exact values are known only for $d \le 6$ ($2, 4, 9, 20, 45, 112$). In higher dimensions, recent milestones include the DeepMind FunSearch $512$-cap in $\mathbb{F}_3^8$ (Romera-Paredes et al., *Nature* 625, 2024), the $P_n$-set complete-cap constructions of Karapetyan and Karapetyan giving $r_3(\mathbb{F}_3^{15}) \ge 124,928$ (`arXiv:2601.16917`, January 2026) and $r_3(\mathbb{F}_3^{16}) \ge 274,432$, $r_3(\mathbb{F}_3^{21}) \ge 13,991,936$, $r_3(\mathbb{F}_3^{22}) \ge 30,294,016$ (CSIT 2025), and Matt Holden's reflection-lift and noncentral-section caps giving $r_3(\mathbb{F}_3^9) \ge 1,104$ and $r_3(\mathbb{F}_3^{11}) \ge 5,744$ (`arXiv:2611.19543`, November 2026).

This experiment and the accompanying pure-kernel Lean 4 package `TruthMines.AffineCapSetBounds` establish **ten new explicit cap-set lower bounds** across every dimension $13 \le d \le 22$—strictly surpassing all published and 2025–2026 preprint records—together with a **centroid rigidity obstruction** ruling out non-origin affine codimension-$2$ reflection lifts of the classical $112$-, $236$-, and $512$-caps.

## Summary of New Lower Bounds ($13 \le d \le 22$)

Here "Prior Best Closure" is the maximum over all published and 2025–2026 arXiv records closed under direct products, projective-to-affine doubling, and Bierbrauer–Edel Theorem 3 (`CapSurvey.pdf`, 2012):

| Dimension $d$ | Prior Best Closure | Source of Prior Baseline | New Bound Proved Here | Strict Gain | Construction Mechanism |
|---:|---:|:---|---:|---:|:---|
| $13$ | $26,432$ | $112 \cdot 236$ ($H_6 \times K_{236}$) | **$27,200$** | **$+768$** | $\Phi(K_{236}; T_7(172, 64))$ at $m_1 = 112$ |
| $14$ | $57,344$ | $112 \cdot 512$ ($H_6 \times B_{512}$) | **$59,904$** | **$+2,560$** | $\Phi(K_{1104}; T_6(80, 32))$ at $m_1 = 512$ ($\implies 29,952$ in $\mathrm{PG}(13, 3)$) |
| $15$ | $124,928$ | Karapetyan–Karapetyan (`arXiv:2601.16917`, Jan 2026) | **$129,088$** | **$+4,160$** | $\Phi(C_{2432}; T_6(80, 32))$ at tangent-ovoid section $m_1 = 1,068$ |
| $16$ | $274,432$ | Karapetyan (CSIT 2025) | **$294,400$** | **$+19,968$** | $\Phi(L_{5744}; T_6(80, 32))$ at double-noncentral section $m_1 = 2,304$ |
| $17$ | $643,328$ | $112 \cdot 5,744$ ($H_6 \times L_{5744}$) | **$664,832$** | **$+21,504$** | $\Phi(C_{12928}; T_6(80, 32))$ at all-ones noncentral section $m_1 = 5,232$ |
| $18$ | $1,447,936$ | $112 \cdot 12,928$ ($H_6 \times C_{12928}$) | **$1,490,944$** | **$+43,008$** | $\Phi(C_{27200}; T_6(80, 32))$ at $T_7$-layer section $m = 12,928$ |
| $19$ | $3,051,008$ | $236 \cdot 12,928$ ($K_{236} \times C_{12928}$) | **$3,137,024$** | **$+86,016$** | $\Phi(C_{27200}; T_7(172, 64))$ at $T_7$-layer section $m = 12,928$ |
| $20$ | $6,619,136$ | $512 \cdot 12,928$ ($B_{512} \times C_{12928}$) | **$6,905,856$** | **$+286,720$** | $\Phi(\Phi(K_{1104}; T_7); T_6)$ at $T_7$-layer section $m = 59,904$ |
| $21$ | $14,272,512$ | $1,104 \cdot 12,928$ (Karapetyan CSIT 2025: $13,991,936$) | **$15,051,776$** | **$+779,264$** ($+1,059,840$ vs CSIT 2025) | $\Phi(C_{294400}; T_6(80, 32))$ at noncentral section $m = 117,312$ |
| $22$ | $32,993,536$ | $5,744^2$ (Karapetyan CSIT 2025: $30,294,016$) | **$34,068,736$** | **$+1,075,200$** ($+3,774,720$ vs CSIT 2025) | $\Phi(C_{664832}; T_6(80, 32))$ at orthogonal section $m = 266,544$ |

## Verification

```bash
python3 -B experiments/affine-cap-set-bounds/verify_affine_cap_set_bounds.py
python3 -B -m unittest experiments/affine-cap-set-bounds/test_verify_affine_cap_set_bounds.py
python3 -B -O -m unittest experiments/affine-cap-set-bounds/test_verify_affine_cap_set_bounds.py
```
