# Cyclic Avoidance of Binary Abelian Powers: $5 \le \mathcal{A}(2) \le 6$

## Main Result

Let $w^\omega = w w w \cdots$ denote the infinite periodic repetition of a nonempty finite word
$w \in \{0, 1, \dots, k-1\}^+$. Following Jarkko Peltomäki and Markus A. Whiteland,
*"Avoiding abelian powers cyclically"*, *Advances in Applied Mathematics* **121** (2020), 102095
(`arXiv:2006.06307`, `doi:10.1016/j.aam.2020.102095`), a word $w$ **avoids abelian $N$-powers
cyclically** if every abelian $N$-power $u_0 u_1 \cdots u_{N-1}$ ($u_i \sim_{\mathrm{ab}} u_j$,
$|u_i| = m \ge 1$) occurring in $w^\omega$ satisfies $m \ge |w|$. The **cyclic abelian power
avoidance threshold** $\mathcal{A}(k)$ is the least integer $N \ge 2$ such that for every length
$n \ge 1$, there exists a $k$-ary word of length $n$ avoiding abelian $N$-powers cyclically.

Peltomäki and Whiteland (2020, Theorem 1.1) proved $5 \le \mathcal{A}(2) \le 8$, leaving the exact
value of $\mathcal{A}(2) \in \{5, 6, 7, 8\}$ open.

This package proves **$5 \le \mathcal{A}(2) \le 6$** completely in the Lean 4 kernel (`0 sorry`,
`0 native_decide`, standard axioms only), lowering the best-known upper bound on $\mathcal{A}(2)$
by two steps:

- `exists_binary_cyclic_abelian_six_avoiding` (`MainBound.lean`):
  $$\forall n \ge 1,\quad \exists w \in \{0, 1\}^n,\quad \mathrm{AvoidsAbelianPowersCyclically}\ 6\ w.$$
- `allLengthsAvoidAbelianPowersCyclically_two_six` (`MainBound.lean`):
  `AllLengthsAvoidAbelianPowersCyclically 2 6`.
- `cyclicAbelianPowerThreshold_two_bounds` (`MainBound.lean`):
  `5 ≤ cyclicAbelianPowerThreshold 2 ∧ cyclicAbelianPowerThreshold 2 ≤ 6`.

## Proof Architecture

1. **Period Reflection and Small-Length Verification (`Defs.lean`, `PeriodReflection.lean`,
   `Construction.lean`)**:
   - Formalizes Peltomäki–Whiteland Lemma 2.7 (`period_reflection`): any cyclic abelian $N$-power
     of period $m$ with $|w|/2 < m < |w|$ reflects to a cyclic abelian $N$-power of complementary
     period $|w| - m \le |w|/2$, reducing cyclic avoidance to periods $1 \le m \le \lfloor |w|/2 \rfloor$.
   - Exhaustively certifies in the kernel that no binary word of length $8$ avoids abelian
     $4$-powers cyclically (`no_binary_length_eight_avoids_four`, OEIS `A334831`), giving
     $\mathcal{A}(2) \ge 5$.
   - Certifies explicit binary words of every length $1 \le n \le 279$ (`exists_cyclic_six_avoiding_of_lt_280`)
     using a 16-bit SIMD-within-a-bignum (SWAR) pure-kernel `Nat` verifier (`checkSwarSix_sound`).

2. **Abelian $4$-Free Morphism and Uniform Reversed-Complement Construction (`Morphism.lean`,
   `Construction.lean`)**:
   - Uses Justin's binary abelian $4$-free morphism $\tau(0) = 0100$, $\tau(1) = 011$, proving
     abelian $4$-freeness of $\tau^t(0)$ for all $t \ge 0$ (`tauIter_abelianFourFree`) via a
     modulo-$5$ zero-excess invariant, together with uniform factor discrepancy bounds
     $\Delta(u) = 2|u|_0 - |u|$ across all lengths (`\ge -3` universally; `|\Delta| \le 12` for
     $|u| \le 28$; `\ge 1` for $|u| \ge 29$; `\ge 6` for $|u| \ge 64$; `\ge 8` for $|u| \ge 78$;
     `\ge 10` for $|u| \ge 86`).
   - For $n \ge 280$, $k = \lfloor n / 2 \rfloor \ge 140$, and shift $s \in \{0, \dots, 23\}$ into
     $W = \tau^t(0)$ ($t = n + 6$), defines $w = (W.\mathrm{drop}\ s).\mathrm{take}\ k$ and
     $$G(W, n, s) = \begin{cases}
       \overline{w} \, 0 \, w & \text{if } n = 2k + 1, \\
       \overline{w} \, w & \text{if } n = 2k \text{ with } k \text{ odd}, \\
       \overline{w}[0..k-2] \, w[0] \, w & \text{if } n = 2k \text{ with } k \text{ even},
     \end{cases}$$
     where $\overline{w}$ is the reversed bitwise complement of $w$. For even $n = 2k$, the parity
     adjustment ensures $|G|_0 \equiv 1 \pmod{2}$ (`buildG_even_count_odd`), ruling out period
     $m = k$ immediately (`no_half_period_even`).

3. **Four-Regime Period Reduction and Symmetric Four-Piece Deletion (`RegimeSmallMed.lean`,
   `StructuralReduction.lean`)**:
   - **Regime 1 ($1 \le m \le 28$)**: Since $w$ and $L_{\mathrm{pure}}$ are abelian $4$-free, any
     $6$-block occurrence of period $m \le 28$ must straddle Seam 1 or Seam 2 and therefore lies
     inside a fixed-size local window of length $224 + |\mu|$ around Seam 1 or length $224$ around
     Seam 2.
   - **Regime 2 ($29 \le m \le \lfloor k / 2 \rfloor$)**: Unconditionally impossible for all shifts
     by opposite-sign discrepancy bounds ($\Delta \ge +1$ on $w$ versus $\Delta \le -1$ on
     $L_{\mathrm{pure}}$) combined with abelian $4$-freeness.
   - **Regime 3 ($m > \lfloor k / 2 \rfloor$, $M = n - 2m \ge 29$)**: Two-step block elimination
     forces strict Seam-1 / Seam-2 alternation across all six blocks; full-period rotation yields
     complementary factors $s_0$ in $L_{\mathrm{pure}}$ and $t_0$ in $w$ of length $M$ with
     $\Delta(s_0) = \Delta(t_0)$, contradicting $\Delta(s_0) \le -1 < +1 \le \Delta(t_0)$ for
     $M \ge 29$.
   - **Regime 4 ($1 \le M \le 28$)**: Here $|\Delta(t_0)| \le 12$ implies $|\Delta(u_j)| \le 7$ on
     every block, confining all seam cut differences to $\le 86$ and trapping all seven block
     boundaries strictly inside centered subwords $u$ and $\overline{u}$ of length $110$ or $111$.
     Simultaneously deleting the four equal-length outer pieces $\overline{B}, \overline{A}, A, B$
     of length $d$ reduces every block length by $2d$ and every block zero-count by $d$
     (`fourPiece_deletion_sound`), reducing Regime 4 to cyclic avoidance on a finite synthetic word
     $G_{\mathrm{syn}}$ of length $221$–$224$ over $14$ periods.

4. **Universal Factor-Memoized Certificates (`CertEngine.lean`, `UniversalCertificates.lean`)**:
   - Every factor of $\tau^t(0)$ ($t \ge 5$) of length $\le 451$ occurs in the $3075$-bit cover
     word $\tau^5(0)\tau^5(0)\tau^5(1)\tau^5(1)\tau^5(0)$ (`subword_of_tau5CoverWord`), which has at
     most $338$ distinct factors of length $136$ and at most $335$ distinct factors of length
     $134$ or $135$.
   - Across all four parity modes of $(n \bmod 2, \lfloor n/2 \rfloor \bmod 2)$, pure-kernel
     shift-mask intersection certificates over shift subsets of sizes $6, 9, 12, 7$ in
     $\{0, \dots, 23\}$ prove that for every pair $(U_{\mathrm{end}}, U_{\mathrm{mid}})$ of
     admissible $\tau^t(0)$ factors, some shift $s < 24$ simultaneously passes Seam 1, Seam 2, and
     the synthetic midpoint check (`exists_cyclic_six_avoiding_of_ge_280`).

## Module Layout

| File | Contents |
| :--- | :--- |
| `Defs.lean` | `AbelianEquiv`, `IsAbelianPower`, `periodicWord`, `AvoidsAbelianPowersCyclically`, `cyclicAbelianPowerThreshold` |
| `PeriodReflection.lean` | Period reflection (`m ↔ |w| - m`), sliding-window equivalence, length-`8` lower bound `𝒜(2) ≥ 5` |
| `Morphism.lean` | Morphism `τ`, mod-`5` abelian `4`-freeness proof, two-block factor coverage, factor discrepancy bounds |
| `Construction.lean` | Uniform candidate `buildG`, 16-bit SWAR GMP verifier `checkSwarSix_sound`, verification for `1 ≤ n ≤ 279` |
| `RegimeSmallMed.lean` | Prefix stabilization of `τ^t(0)`, `G^4` reduction, Regime 1 (`1 ≤ m ≤ 28`) and Regime 2 (`29 ≤ m ≤ k/2`) |
| `StructuralReduction.lean` | Odd zero-count for even `n`, strict `S1`/`S2` alternation, Regime 3 (`M ≥ 29`), `fourPiece_deletion_sound`, `structural_reduction_ge_280` |
| `CertEngine.lean` | `packBits1`/`unpackBits1` slicing, `slidePack`, `CodeBST`, `shiftMask`, `checkSwarLinear28_sound`, `checkSwarCyclicRange_sound`, `verifyModeMasks_sound` |
| `UniversalCertificates.lean` | `tau5CoverWord` coverage, pure-kernel factor/mask certificates across all 4 parity modes, `exists_cyclic_six_avoiding_of_ge_280` |
| `MainBound.lean` | `exists_binary_cyclic_abelian_six_avoiding`, `allLengthsAvoidAbelianPowersCyclically_two_six`, `cyclicAbelianPowerThreshold_two_bounds` |
| `Statement.lean` / `Solution.lean` / `Questions.lean` | Settled claim specification (`Statement.lean`), proof (`Solution.lean`), and open follow-up problems (`Questions.lean`) |

## Standalone Verification

An independent Python verifier and unit test suite are provided in
`experiments/cyclic-abelian-powers/`.
