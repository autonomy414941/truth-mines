# Frobenius-Bidegree Determinant Identity and Odd-Characteristic NRC Barrier

This directory formalizes the universal homogeneous Frobenius-bidegree determinant identity for odd prime characteristic and its consequences for Chowdhury's weight-one linear program $M_G^{\uparrow e}$ on normal rational curve (NRC) arcs, including the complete unconditional elimination of the subarc weight-one route $W(G)$ over every field $\mathbb{F}_{3^h}$ ($h \ge 2$) in every open dimension above Ball's bound, together with the sharp $p \ge 5$ trace-product rank drop separating characteristic $3$ from characteristics $p \ge 5$.

Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Mathematical summary

For an odd prime $p$, an integer $e \ge 0$, and $M = (p - 1)(e + 1)$ projective points $P_i = (x_i : y_i)$ in $\mathrm{PG}(1, R)$ over a commutative ring $R$ of characteristic $p$, consider the squarefree exterior algebra $A = R[X_0, \dots, X_{M-1}] / (X_i^2)$ and the Frobenius socle
$$\Sigma = \prod_{r=0}^e L_r^{p-1} \in A_M, \qquad L_r = \sum_{i=0}^{M-1} x_i^r y_i^{e-r} X_i.$$
Let $c(x, y) = [X_{\mathrm{univ}}]\,\Sigma$ denote its top-degree coefficient, and let $\mathcal{M}_{p, e}(x, y)$ be the $M \times M$ matrix of homogeneous Frobenius-bidegree monomials
$$\bigl(\mathcal{M}_{p, e}(x, y)\bigr)_{i, (a, b)} = x_i^{a + pb}\, y_i^{((p - 2) + pe) - (a + pb)}, \qquad 0 \le a \le p - 2,\; 0 \le b \le e.$$

1. **Universal homogeneous Frobenius-bidegree determinant identity** (`det_frobeniusBidegree_hom` in `DeterminantIdentity.lean`):
   Over any commutative ring $R$ of odd prime characteristic $p$,
   $$\det \mathcal{M}_{p, e}(x, y) = (-1)^{e+1} \Bigl(\prod_{0 \le i < j < M} (x_j y_i - x_i y_j)\Bigr) c(x, y).$$
   In particular, on any projectively distinct subset $D \subseteq \mathrm{PG}(1, F)$ over a field $F$ of characteristic $p$, every $M$-subset $E \subseteq D$ satisfies $c(E) = 0$ if and only if some nonzero homogeneous Frobenius-bidegree form $f \in W_{p, e}$ vanishes on all of $D$.

2. **General-field and finite-field Frobenius-twist root bounds** (`RootBounds.lean`):
   - **General field** (`exists_nonzero_cauchyCoeff_of_card_ge_general`): for any field $F$ of odd prime characteristic $p$ and any projectively distinct set $D \subseteq \mathrm{PG}(1, F)$ with $|D| \ge (p - 1)(e + 1) + e$, there exists an $M$-subset $E \subseteq D$ with $c(E) \ne 0$.
   - **Finite field Frobenius twist** (`exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist`): for $|F| = p^h$ ($h \ge 2$) and $0 \le e < p^{h-1}$, raising $f(t)$ to the $p^{h-1}$-th power modulo $t^{p^h} - t$ yields a nonzero polynomial of degree at most $(p - 2)p^{h-1} + e$, so every projectively distinct $D$ with $|D| \ge (p - 2)p^{h-1} + e + 1$ contains an $M$-subset $E$ with $c(E) \ne 0$.
   - **Degenerate regime** (`cauchyCoeff_eq_zero_of_ge_q_div_p`): when $e \ge p^{h-1}$ over $|F| = p^h$ ($h \ge 1$), the polynomial $t^{p^h} - t$ already lies in $W_{p, e}$ (with homogeneous form vanishing on $\mathrm{PG}(1, F)$), so $c(E) = 0$ for every $M$-subset $E$ of projectively distinct points.

3. **Sharp $p \ge 5$ trace-product rank drop** (`exists_trace_product_zero_locus`, `trace_product_zero_locus_F125`, `trace_product_zero_locus_F343` in `RootBounds.lean`):
   For any odd prime $p \ge 5$, $h \ge 3$, $1 \le r \le p - 2$, and $r p^{h-2} \le e$, the trace product $\prod_{a=0}^{r-1} (\mathrm{Tr}_{\mathbb{F}_{p^h}/\mathbb{F}_p}(t) - a)$ lies in $W_{p, e}$ and vanishes on $\infty$ together with $r$ affine trace fibers — yielding $r p^{h-1} + 1$ projectively distinct points in $\mathrm{PG}(1, p^h)$ on which every $M$-subset $E$ has $c(E) = 0$. This exceeds the complement size $|D| = m - (k - 1)$ inside the open MDS band at, for instance, $\mathbb{F}_{125}$ ($k = 57, e = 15$: $76 > 70$) and $\mathbb{F}_{343}$ ($k = 159, e = 29$: $197 > 186$).

4. **Chowdhury weight-one barrier and complete characteristic-$3$ elimination** (`ChowdhuryBarrier.lean`):
   - `det_nrcMatrix` and `chowdhuryMatrix_entry_factor`: universal homogeneous NRC Vandermonde determinant and sign-free entry factorization of the raw lifted incidence matrix $M_G^{\uparrow e}$.
   - `leftKernelVec_mul_chowdhuryMatrix_eq_zero`: explicit Frobenius-socle left-kernel vectors $w_T(C) = (X_T \cdot \Sigma)(\mathrm{univ} \setminus C) / \Delta(C)^e$ annihilating every column of $M_G^{\uparrow e}$.
   - `no_unit_in_colSpace_general` and `no_unit_in_colSpace_frobeniusTwist`: no standard unit vector lies in the column space of $M_G^{\uparrow e}$ under the general-field or Frobenius-twist cardinality bounds.
   - `no_unit_in_colSpace_char_three_all_open`: for $p = 3$, **every** $h \ge 2$, **every** open dimension $k \ge 3^{h-1} + 3$ above Ball's bound, and **every** $m$-point NRC arc $G \subset \mathrm{PG}(1, 3^h)$ with $m = 2k - 3 + e$, no standard unit vector lies in the column space of $M_G^{\uparrow e}$.

## File inventory

- `SqFree.lean`: squarefree exterior algebra `SqFree m R`, linear multiplication `mulLin`, monomial multiplication `mulMonomial`, `frobeniusSocle`, nilpotence (`mulLin_pow_char_eq_zero`), and top-degree extraction `cauchyCoeff`.
- `TruncatedDerivation.lean`: truncated differential operator $D_x$ in characteristic $p$ (`pDeriv` on `MvPolynomial`), Leibniz rule, and exact action on Frobenius-bidegree determinants.
- `DeterminantIdentity.lean`: universal homogeneous Frobenius-bidegree determinant identity (`det_frobeniusBidegree_hom`) proved in `MvPolynomial` over `ZMod p` via the truncated derivation and specialized to any commutative ring of characteristic $p$.
- `RootBounds.lean`: `ProjDistinct`, linear-algebraic minor-vanishing equivalence, general-field root bound, finite-field Frobenius-twist root bound, degenerate-regime vanishing, and sharp $p \ge 5$ trace-product zero loci.
- `ChowdhuryBarrier.lean`: universal homogeneous NRC Vandermonde determinant, raw matrix `chowdhuryMatrix`, explicit Frobenius-socle left kernel `leftKernelVec`, weight-one exclusion criterion, and complete characteristic-$3$ elimination `no_unit_in_colSpace_char_three_all_open`.
- `Statement.lean`: core definitions (`SqFree`, `frobeniusSocle`, `cauchyCoeff`, `cauchyCoeffFull`, `frobeniusBidegreeMatrix`, `ProjDistinct`, `nrcMatrix`, `chowdhuryMatrix`) and all 10 headline `Claim.*` propositions.
- `Solution.lean`: proves all 10 headline theorems (`frobenius_bidegree_determinant_identity`, `frobenius_bidegree_char_three_all_open_barrier`, `exists_nonzero_cauchyCoeff_of_card_ge_general`, `exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist`, `cauchyCoeff_eq_zero_of_ge_q_div_p`, `exists_trace_product_zero_locus`, `trace_product_zero_locus_F125`, `trace_product_zero_locus_F343`, `no_unit_in_colSpace_general`, `no_unit_in_colSpace_frobeniusTwist`).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.FrobeniusBidegreeNrcBarrier.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/FrobeniusBidegreeNrcBarrier/*.lean
```
