# Linear-Size Symmetric Linear IPS Refutations of the Cai–Fürer–Immerman Equations

- [Defs.lean](Defs.lean): faithful definitions of algebraic circuits, $\Gamma$-symmetry
  (`AlgebraicCircuit`, `ExtendsToAutomorphism`), `IPS` and `Γ-sym-IPS_LIN`
  (`IsIPSCertificate`, `IsYLinear`, `IsSymLinearIPSRefutation`), and the Cai–Fürer–Immerman
  polynomial system $F_{\mathrm{CFI}}(G, u, a)$ over $\mathbb{F}_2$ under $\Gamma(G)$
  (`cfiAxiom`, `CFISymGroup`, `cfiActVar`, `cfiActAxiom`).
- [LocalGadgets.lean](LocalGadgets.lean): $\Gamma(G)$-equivariance (`cfiAxiom_equivariant`),
  `3`-regular incidence frames (`incEquiv`), $2|E| = 3|V|$
  (`two_mul_card_edges_eq_three_mul_card_verts`), and the exact characteristic-`2` polynomial
  identities (`local_ttau_ring_identity`, `local_tau_ring_identity`) for the constant-size
  $\vec{y}$-linear vertex parity gadgets.
- [ParityInvolution.lean](ParityInvolution.lean): pure-$\vec{x}$ vertex parity recurrence
  (`muPairFin`) and the fixed-point-free half-edge involution (`globalEvenHalfEdgeSum_eq_zero`)
  proving $\mu_m(\vec{x}) = 1$ (`muPairFin_last_eq_one`).
- [Circuit.lean](Circuit.lean): explicit $\Gamma(G)$-symmetric $\vec{y}$-linear DAG construction
  (`RawGate`, reachability pruning to `cfiCircuit`) and proof of
  `exists_cfi_linear_sym_ips_refutation`.
- [Main.lean](Main.lean): main theorem `cfi_linear_sym_ips_refutation` (alongside an unnamed `K₄`
  `example` verifying non-vacuity of the `3`-regularity hypothesis rather than providing
  independent evidence for the construction).

## External open problem and scope

Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
[Symmetric Proofs in the Ideal Proof System](https://doi.org/10.4230/LIPIcs.MFCS.2025.40),
*50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*,
LIPIcs vol. 345, pp. 40:1–40:18 (full version: [arXiv:2504.16820](https://arxiv.org/abs/2504.16820),
pp. XX:1–XX:35).

For a finite `3`-regular undirected simple graph $G = (V, E)$ and a distinguished vertex $u \in V$,
the unsatisfiable Cai–Fürer–Immerman equation system $F_{\mathrm{CFI}}(G, u, 1)$ over
$\mathbb{F}_2$ (Definition 14, LIPIcs p. 40:13 / arXiv p. XX:13) is invariant under the
even-degree edge-flip group
$$
\Gamma(G) = \left\{ \pi \in \mathbb{F}_2^{E} \;\middle|\; \forall v \in V,\; \sum_{e \in E(v)} \pi(e) = 0 \right\}
$$
acting by $\pi(x^e_i) = x^e_{i + \pi_e}$. For a graph with $c$ connected components,
$|\Gamma(G)| = 2^{|E| - |V| + c}$ (a positive power of $2$ on every nonempty `3`-regular simple
graph since $|E| = \frac{3}{2}|V| > |V|$), so orbit-averaging symmetrization (Theorems 7 and 22)
fails in characteristic `2`, and general `sym-IPS_LIN` is incomplete over $\mathbb{F}_2$
(Example 6, LIPIcs p. 40:9 / arXiv p. XX:9). Dawar, Grädel, Kullmann, and Pago showed that
$F_{\mathrm{CFI}}(G, u, 1)$ admits polynomial-size non-$\vec{y}$-linear $\Gamma(G)$-symmetric IPS
refutations (Theorem 15, LIPIcs p. 40:14 / arXiv p. XX:14) via a circuit of degree $4|V|$ in the
axiom placeholders $\vec{y}$, whereas for $\vec{y}$-linear symmetric IPS refutations
($\mathrm{sym\text{-}IPS}_{\mathrm{LIN}}$) their best upper bound was $O(2^{|E|})$ (Theorem 16,
LIPIcs p. 40:14 / arXiv p. XX:14; summary table, LIPIcs p. 40:4 / arXiv p. XX:4). They posed as an
open question (Section 1, LIPIcs p. 40:3 / arXiv p. XX:3; Section 6.1, LIPIcs p. 40:14 / arXiv
p. XX:14; Section 7, LIPIcs p. 40:16 / arXiv p. XX:16) whether the $O(2^{|E|})$ upper bound in
Theorem 16 can be improved or whether $F_{\mathrm{CFI}}(G, u, 1)$ gives an exponential separation
between `sym-IPS` and `sym-IPS_LIN` (see also the authors' August 2025 workshop slides,
[slides 10–11](https://www.cst.cam.ac.uk/~btp26/slidesPC25workshop.pdf#page=16), which updated the
pigeonhole bound to polynomial while retaining the exponential $O(2^n)$ linear symmetric IPS bound
on the CFI equations as the candidate lower-bound family).

`cfi_linear_sym_ips_refutation` resolves this question by constructing, for every finite
`3`-regular simple graph $G = (V, E)$ and every $u \in V$, an explicit $\Gamma(G)$-symmetric
$\vec{y}$-linear IPS refutation of $F_{\mathrm{CFI}}(G, u, 1)$ over $\mathbb{F}_2$ of linear
gate count $|D| \le 55 |V|$. Consequently, the CFI equation systems do not separate `sym-IPS`
from `sym-IPS_LIN`.

**Model notes and scope boundaries:** Definition 14 in Dawar et al. assumes $G$ is connected;
`cfi_linear_sym_ips_refutation` drops connectedness, giving a strict generalization to arbitrary
finite `3`-regular simple graphs. Section 3.2 (LIPIcs p. 40:7 / arXiv p. XX:7) writes the proof
size formula as $\min(|D|, |X| + |Y|)$ while describing it in prose as at least the instance size
$|X| + |Y| = 8|V| + 5|E| = \frac{31}{2}|V|$; bounding the circuit gate count $|D| \le 55|V|$
bounds both $|D|$ and $\max(|D|, |X| + |Y|)$ by $55|V|$. This result applies specifically to the
CFI equation system $F_{\mathrm{CFI}}(G, u, 1)$ over $\mathbb{F}_2$ under $\Gamma(G)$ and does not
establish general super-polynomial lower bounds against `sym-IPS` or `sym-IPS_LIN`.

## Proof strategy and DAG accounting

1. **Local $\vec{y}$-linear parity gadgets without orbit products (`LocalGadgets.lean`):** In the
   non-linear proof of Theorem 15 (`arXiv:2504.16820`, Lemma 26), the local vertex parity
   polynomials at $E(v) = (e_0, e_1, e_2)$,
   $$
   t_{\mathrm{bad}}(v)(\vec{x}) = \sum_{i+j+k \neq a_v} x^{e_0}_i x^{e_1}_j x^{e_2}_k, \qquad
   \tau(v)(\vec{x}) = 1 + t_{\mathrm{bad}}(v)(\vec{x}), \qquad
   \tilde{\tau}(v)(\vec{x}) = \sum_{i+j+k = a_v} x^{e_0}_i x^{e_1}_j x^{e_2}_k
   $$
   with $a_v = [v = u] \in \mathbb{F}_2$, were derived via `4`-fold $\Gamma_v$-orbit products of
   vertex placeholders $\vec{y}$. Because $\Gamma(G) \le \mathbb{F}_2^E$ fixes every vertex and
   edge (only flipping the bit index $i \in \mathbb{F}_2$ on each edge), each vertex's fixed
   incidence frame $e_F(v) : \mathrm{Fin}\,3 \simeq E(v)$ is invariant under $\Gamma(G)$ and admits
   the $\vec{y}$-linear decompositions
   * $\widetilde{L}_v(\vec{x}, \vec{y}) = \sum_{i+j+k = a_v} x^{e_1}_{1-j} x^{e_2}_{1-k} \, y_{v,(i,j,k)}$,
   * $L_v(\vec{x}, \vec{y}) = \sum_{i+j+k = a_v} x^{e_1}_{1-j}(1 + x^{e_2}_0 + x^{e_2}_1) y_{v,(i,j,k)} + \sum_{i+j+k \neq a_v} x^{e_1}_{1-j} x^{e_2}_k y_{v,(i,j,k)} + (x^{e_1}_0 + x^{e_1}_1) y_{e_0} + y_{e_1}$,
   which evaluate at $F_{\mathrm{CFI}}(G, u, 1)$ to $\tilde{\tau}(v)(\vec{x})$ and
   $\tau(v)(\vec{x})$ as exact polynomial identities over $\mathbb{F}_2[\vec{x}]$ (without
   Boolean axioms).
2. **Bilinear $\vec{y}$-degree-`1` recurrence and collision-free single-sink DAG (`Circuit.lean`):**
   Enumerate $V$ via $e_V : \mathrm{Fin}(m+1) \simeq V$ ($|V| = m + 1$). Alongside the pure-$\vec{x}$
   local gates $t_{\mathrm{bad}}(v)$, $\tau(v)$, and $\tilde{\tau}(v)$, maintain pure-$\vec{x}$
   even/odd parity accumulators $(U^\mu_0, \widetilde{U}_0) = (\tau(e_V(0)), \tilde{\tau}(e_V(0)))$
   and, for each step $s \in \{0, \dots, m-1\}$ with $w = e_V(s+1)$:
   $$
   U^\mu_{s+1} = U^\mu_s \cdot t_{\mathrm{bad}}(w) + \tau(w) + \widetilde{U}_s \cdot \tilde{\tau}(w), \qquad
   \widetilde{U}_{s+1} = U^\mu_s \cdot \tilde{\tau}(w) + \tilde{\tau}(w) + \widetilde{U}_s \cdot t_{\mathrm{bad}}(w),
   $$
   together with the $\vec{y}$-linear refutation gates $C^{\mathrm{lin}}_0 = L_{e_V(0)}$ and
   $$
   C^{\mathrm{lin}}_{s+1} = C^{\mathrm{lin}}_s \cdot t_{\mathrm{bad}}(w) + L_w + \widetilde{U}_s \cdot \widetilde{L}_w.
   $$
   In `RawGate G m`, distinct constructors represent all candidate gates: `1` constant gate,
   $3|E|$ edge-variable/edge-axiom input gates (`xIn`, `yeIn`), $40|V|$ per-vertex input and
   gadget gates (`8` each of `yvTriple`, `cubic`, `lTtauTerm`, `lTauTerm`, plus `tBad`, `tau`,
   `ttau`, `lTtau`, `onePlusXg`, `xfSum`, `lTauEdgeE`, `lTau`), and $9m$ step gates (`3` each for
   $U^\mu$, $\widetilde{U}$, and $C^{\mathrm{lin}}$), preventing any fan-in operand collapse in
   the `Finset`-wire representation. Using $2|E| = 3|V|$, the raw gate count satisfies
   $$
   |\mathrm{RawGate}| = 1 + 3|E| + 40|V| + 9(|V| - 1) = \frac{107}{2}|V| - 8 \le 55|V|.
   $$
   Pruning `RawGate G m` to `ReachableGate` (gates with a directed path to `rawOut`) drops unused
   terminal accumulator gates while retaining all children of every retained gate, guaranteeing a
   connected single-sink DAG invariant under the involution `rawSigma π` for every
   $\pi \in \Gamma(G)$.
3. **Half-edge parity involution (`ParityInvolution.lean`):** Expanding $\mu_m(\vec{x}) + 1$ over
   half-edge bit assignments $B : \prod_{v \in V} (E(v) \to \mathbb{F}_2)$ with even total
   satisfaction parity $\sum_{v \in V} \mathrm{satBit}(v, B_v) = 0$, `3`-regularity ($|V|$ even)
   and $\sum_{v \in V} a_v = 1$ force $\sum_{e \in E} \mathrm{edgeDiscrepancy}(B, e) = 1$, so at
   least one edge is conflicted. Adding `1` to both half-edge bits of the first conflicted edge
   $e^\star$ defines a fixed-point-free involution preserving total satisfaction parity, the
   conflicted-edge set (hence $e^\star$), and the monomial $\prod_{v, e} x^e_{B(v, e)}$ (since
   $x^{e^\star}_0 x^{e^\star}_1 = x^{e^\star}_1 x^{e^\star}_0$), cancelling all terms in
   characteristic `2` and proving $C^{\mathrm{lin}}_m(\vec{x}, F_{\mathrm{CFI}}) = \mu_m(\vec{x}) = 1$.
