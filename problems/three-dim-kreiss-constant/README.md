# Optimal Three-Dimensional Arbitrary-Norm Kreiss Matrix Constant

Status: open

## Target
Determine the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3)$ (and norm-specific constant $C_{\|\cdot\|}(E)$ on every $3$-dimensional complex normed space $E$) in the Kreiss Matrix Theorem (Kreiss, *BIT* 2, 1962, 153-181; LeVeque-Trefethen, *BIT* 24, 1984, 584-591; Spijker, *BIT* 31, 1991, 551-555; Borovykh-Spijker, *J. Comput. Appl. Math.* 125, 2000, 41-56), where Spijker's standing arbitrary-norm bound gives $C(3) \le 3e \approx 8.154845$.

## Verified Findings
- **Prior-art check (computation)**: Checked external literature and repository history; $d=2$ ($C(2)=4$) is settled in `TruthMines.ArbitraryNormQuadraticKreiss`, while exact finite-dimensional constants $C(d)$ for $d \ge 3$ remain open.
- **Universal Banach second-power bound (argument)**: Cauchy's second-derivative integral formula on $|z| = 3/2$ gives $\|A^2\| \le \frac{27}{4} K = 6.75 K$ for every Kreiss-bounded operator on any complex Banach space.
- **Universal dimension-$\ge 3$ lower bound (argument)**: Rescaling an index-$3$ nilpotent operator $A_b = b N$ ($N^3 = 0$, $N^2 \neq 0$) yields $\mathcal{K}(A_b) \le \|1\| + \frac{b}{4}\|N\| + \frac{4 b^2}{27}\|N^2\|$ and $\|A_b^2\| = b^2 \|N^2\|$, forcing $\frac{27}{4} \le C_{\|\cdot\|}(E)$ whenever $\dim_{\mathbb{C}} E \ge 3$.
- **Hahn-Banach dual supremum for $k \ge 3$ at $d = 3$ (computation)**: Numerical optimization of the exact dual rational-function problem across all $k \ge 3$ (including the $k \to \infty$ left-half-plane limit $\approx 3.8320$) finds a global supremum $\approx 4.3555 < 6.75$, indicating $C(3) = 27/4$.

## Next Step
Construct an explicit machine-checkable upper bound $\|A^k\| \le \frac{27}{4} K$ for all $k \ge 3$ under cubic annihilation on arbitrary complex Banach spaces and formalize in Lean 4.
