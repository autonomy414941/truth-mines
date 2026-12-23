# Structural Spectral Impossibility of Distributed HDX/qLTC/PEPS Constant-Gap Amplification

## External Open Problem Addressed

In relation to the constant-promise-gap ($b - a = \Omega(1)$) Quantum PCP Conjecture
([Open Quantum Problem A6](https://openquantumproblems.com/p/A6); Aharonov, Arad, and Vidick,
*ACM SIGACT News* **44**(2), 47–79 (2013), [`arXiv:1309.7495`](https://arxiv.org/abs/1309.7495)),
Bafna, Nguyen, and Zhang (*Gap Amplification for Local Hamiltonians with Combinatorial Soundness*,
FOCS 2026, [`arXiv:2610.04952v1`](https://arxiv.org/abs/2610.04952)) proved (`Theorem 9.3`) that
combining distributed gap amplification on 2-dimensional bounded-degree high-dimensional expanders
(HDXs) with linear-distance constant-rate quantum locally testable codes
([`arXiv:2609.26735`](https://arxiv.org/abs/2609.26735);
[`arXiv:2609.28028`](https://arxiv.org/abs/2609.28028)) and 2-local Bell-teleportation PEPS parent
Hamiltonians reduces 2-local Hamiltonians to 2-local Hamiltonians
$$H \;=\; H_{\mathrm{TN}} + \mathbb{E}_{v \sim X(1)}\, h_v, \qquad
  H_{\mathrm{TN}} \;=\; \frac{1}{2|V|}\sum_{v \in V} h_v^{\mathrm{TN}}
    + \frac{1}{2|E|}\sum_{e \in E} h_e^{\mathrm{TN}},$$
achieving **constant combinatorial soundness** $\epsilon = \Theta(1)$—meaning every global quantum
state $|\psi\rangle$ on `NO` instances violates a constant fraction of local projectors sampled from
$H$—in the growing HDX degree regime $D = (1/\lambda)^{O(d^2)} \to \infty$ (where spectral expansion
$\lambda \ll \epsilon$ requires $D \to \infty$) and small teleportation gray-box deformation
parameter $\delta \to 0$.

In **Section 2.6 (*"Towards Quantum Soundness"*)** and **Remarks 9.4–9.5**, Bafna, Nguyen, and Zhang
explicitly leave open whether this 2-local distributed teleportation-PEPS parent + output
Hamiltonian construction (or its non-commuting friendly-postselection variant) achieves **general
quantum spectral soundness** $\lambda_{\min}(H) = \Omega(1)$ on `NO` instances:

1. **Commuting parent + output Hamiltonian ($A_\eta = I$, Sections 8.2–8.4 and 9)**: Each vertex
   $v \in V$ carries internal and outgoing communication EPR pairs, $M_v$ postselected measurement
   ancillas, and a local output register, deformed by the isotropic Bell-diagonal gray-box operator
   $Q_v(\delta)$ (`Definition 8.2`: weight $1$ on $|\Phi_I\rangle^{\otimes (s_v + k_v)}$ and weight
   $\delta / \sqrt{4^{s_v + k_v} - 1}$ on each of the remaining $4^{s_v + k_v} - 1$ multi-pair Bell
   states). While `Remark 9.4` notes that postselecting measurement ancillas onto $|0\rangle$ can
   destroy witness entanglement on `NO` instances requiring entangled proofs, it leaves open whether
   quantum spectral soundness holds on frustrated instances whose combinatorial soundness requires
   zero ancilla postselection ($M_v = 0$).
2. **Non-commuting friendly-postselection deformation ($A_\eta$, Section 2.6 and Remark 9.4)**:
   To preserve entanglement across measurement steps and target full quantum spectral soundness,
   `Section 2.6` and `Remark 9.4` propose replacing hard $|0\rangle$-postselection on each
   postselected ancilla by the invertible non-commuting operator
   $A_\eta = \sqrt{1 - \eta}\,|1\rangle\langle 1| + \sqrt{\eta}\,|0\rangle\langle 0|$ with
   $\eta = 1/2 - o(1)$, deforming each vertex tensor space by
   $\Lambda_{v,\eta} = Q_v(\delta) \otimes A_\eta^{\otimes M_v} \otimes I_{\mathrm{out}}$.

`TruthMines.DistributedPEPSGapObstruction` resolves this quantum spectral soundness question in the
negative across **both** the commuting ($A_\eta = I$) and friendly-postselection ($A_\eta$,
$\eta \in (0, 1]$) regimes—and across arbitrary nowhere-vanishing Bell-diagonal gray-box
deformations—by isolating a universal **separable Bell-vacuum decoupling obstruction** native to
2-local Bell-teleportation PEPS parent Hamiltonians.

## Summary of Main Machine-Checked Results

All local and global operators are formalized directly on `TruthMines.Core` (`pauliMatrix` for the
canonical 2-qubit Bell basis and multi-qubit Pauli teleportation frame, and `SpinSupport.SpinWord`,
`SpinSupport.SpinOp`, `SpinSupport.spinLift`, `Kitaev.vecInner`, `Kitaev.vecNormSq` for heterogeneous
many-body lattice Hamiltonians).

| Theorem | Module | Regime Covered | Machine-Checked Bound / Separation |
| :--- | :--- | :--- | :--- |
| **`bnz_literal_claim81_boundary_violation`** & **`spinLift_mulVec_eq_zero_of_local_ker`** | [`LiteralBoundaryObstruction.lean`](LiteralBoundaryObstruction.lean) | Literal `BNZ26` Claim 8.1 vs. 2-local vertex-internal boundary repair | Proves $[Q_e(\alpha_e), \Pi_{v,0}] \ne 0$ and $(I - \Pi_{v,0}) Q_e(\alpha_e) \lvert\Phi_0\rangle \ne 0$ whenever $\alpha_e \ne 1$, and establishes frustration-free completeness $H_{\mathrm{TN}}\lvert\Phi\rangle = 0$ of the repaired 2-local vertex-internal deformation (`Section 8.2`). |
| **`bnz_separable_vacuum_exponential_collapse`** *(Main Theorem A)* | [`SpectralCollapseAndConservation.lean`](SpectralCollapseAndConservation.lean) | Any 1- and 2-locally consistent `BNZ26` 2-local Hamiltonian $H = H_{\mathrm{TN}} + \mathbb{E}_v h_{\mathrm{out},v}$ with $A_\eta = I$ or friendly postselection $\eta \in (0, 1]$, $k_{\mathrm{out}}(v) \ge k_{\min} \ge 1$, $M_v \le M_{\max}$ | $H \succeq 0$, $\lVert \Psi_{\mathrm{vac}} \rVert^2 = 1$, zero output energy, and $\langle \Psi_{\mathrm{vac}}, H \Psi_{\mathrm{vac}} \rangle \le \left(\frac{1}{2}\right)^{k_{\min}} \eta^{-2 M_{\max}} \left(\frac{3}{2}\delta^2 + \frac{8}{9}\delta^4\right)$. |
| **`universal_bell_diagonal_fault_soundness_conservation`** *(Main Theorem B)* | [`SpectralCollapseAndConservation.lean`](SpectralCollapseAndConservation.lean) | Arbitrary nowhere-vanishing complex Bell-diagonal deformations $\lambda_v(F)$ on any nonempty finite $D$-regular interaction graph ($D \ge 1$, $M_v = 0$) | For vertex gray-box fault probabilities $p_{\mathrm{box}}(v) = \frac{S_v}{1 + S_v}$ ($S_v = \sum_{F \ne 0} \lvert\lambda_v(F)\rvert^2$), $\langle \Psi_{\mathrm{vac}}, H \Psi_{\mathrm{vac}} \rangle \le \frac{3}{2} \cdot \frac{1}{\lvert V\rvert}\sum_{v \in V} p_{\mathrm{box}}(v)$. |
| **`bnz_clique_combinatorial_vs_quantum_gap_collapse`** *(Main Theorem C)* | [`ConcreteCliqueSeparation.lean`](ConcreteCliqueSeparation.lean) | Explicit infinite family `cliqueBNZModel m δ` on $K_{m+3}$ ($d = m + 3 \ge 3$, $M_v = 0$, exact Hermitian idempotent local projectors `orthComplProjMatrix`) for all $m \in \mathbb{N}$ and $\delta > 0$ | **Every** $\Psi \ne 0$ violates $\ge \frac{1}{3}$ of all edges, giving $E_{\mathrm{comb}}(H_{\mathrm{TN}}, \Psi) \ge \frac{1}{6}$, $E_{\mathrm{comb}}(H, \Psi) \ge \frac{1}{12}$, and $0 < \langle \Psi, H \Psi \rangle$, while $0 < \langle \Psi_{\mathrm{vac}}, H \Psi_{\mathrm{vac}} \rangle \le \left(\frac{1}{2}\right)^{m+2}\left(\frac{3}{2}\delta^2 + \frac{8}{9}\delta^4\right) \to 0$. |

### Detailed Theorem Statements

1. **Boundary Non-Commutativity of Literal Claim 8.1 and Frustration-Free 2-Local Repair**
   ([`LiteralBoundaryObstruction.lean`](LiteralBoundaryObstruction.lean)):
   - **`bnz_literal_claim81_boundary_violation`**: On the 3-qubit boundary register comprising an
     internal qubit coupled to an outgoing communication EPR pair in $|\Phi_I\rangle_{1,2} \otimes |0\rangle_3$,
     if an edge gray-box operator $Q_e(\alpha_e) = |\Phi_I\rangle\langle\Phi_I| + \alpha_e (I - |\Phi_I\rangle\langle\Phi_I|)$
     acts across an edge while the vertex check $\Pi_{v,0}$ projects qubits $(1, 3)$ onto $|\Phi_I\rangle$,
     then for every $\alpha_e \ne 1$, $(I - \Pi_{v,0}) Q_e(\alpha_e) |\Phi_0\rangle \ne 0$ and
     $Q_e(\alpha_e) \Pi_{v,0} \ne \Pi_{v,0} Q_e(\alpha_e)$.
   - **`spinLift_mulVec_eq_zero_of_local_ker`**: Formalizes the frustration-free 2-local
     vertex-internal deformation of `BNZ26` Section 8.2 on `SpinSupport.SpinOp`, proving that
     whenever a global state lies in each local deformed subspace, every lifted 1-vertex and
     2-vertex parent check annihilates it.

2. **Main Theorem A — Exponential Quantum Spectral Collapse Under Friendly Postselection**
   ([`SpectralCollapseAndConservation.lean`](SpectralCollapseAndConservation.lean),
   `bnz_separable_vacuum_exponential_collapse`):
   Let $M$ be any `DistributedPEPSModel` over nonempty finite vertex and edge sets $V, E$ with
   postselection ancilla counts $M_{\mathrm{post}} : V \to \mathbb{N}$ ($M_{\mathrm{post}}(v) \le M_{\max}$),
   outgoing communication EPR counts $k_{\mathrm{out}}(v) \ge k_{\min} \ge 1$, PSD contractions
   $0 \preceq h_v, h_e \preceq I$ and PSD output checks $h_{\mathrm{out},v} \succeq 0$, gray-box
   parameter $\delta \ge 0$, and friendly-postselection parameter $\eta \in (0, 1]$ (where $\eta = 1$
   recovers the commuting $A_1 = I$ parent Hamiltonian when $M_{\max} = 0$, and $\eta \in (0, 1)$
   formalizes `Remark 9.4`'s $A_\eta$). Suppose $M$ is **1- and 2-locally consistent**: every single
   vertex $v \in V$ admits a normalized local preimage $W_v$ annihilated by $h_v \circ \Lambda_{v,\eta}$,
   and every single edge $e = (u, v) \in E$ admits a normalized 2-vertex preimage $W_e$ (contracting
   $r_e \ge 1$ shared communication EPR pairs across $e$) annihilated by
   $h_e \circ (\Lambda_{u,\eta} \otimes \Lambda_{v,\eta})$. Then the completely unentangled
   **Bell-vacuum product state**
   $$|\Psi_{\mathrm{vac}}\rangle \;=\; \bigotimes_{v \in V}
     \Bigl(|\Phi_I\rangle^{\otimes (s_{\mathrm{int}}(v) + k_{\mathrm{out}}(v))}
       \otimes |0^{M_{\mathrm{post}}(v)}\rangle \otimes |b_{0,v}\rangle\Bigr)$$
   satisfies $\lVert \Psi_{\mathrm{vac}} \rVert^2 = 1$, zero output energy
   $\langle \Psi_{\mathrm{vac}}, h_{\mathrm{out},v} \Psi_{\mathrm{vac}} \rangle = 0$ for all $v \in V$,
   $H \succeq 0$, and
   $$0 \;\le\; \langle \Psi_{\mathrm{vac}}, H \Psi_{\mathrm{vac}} \rangle
     \;\le\; \left(\frac{1}{2}\right)^{k_{\min}} (\eta^{-1})^{2 M_{\max}}
       \left(\frac{3}{2}\delta^2 + \frac{8}{9}\delta^4\right).$$
   In particular, in the `BNZ26` Theorem 9.3 parameter regime where each vertex transmits one EPR
   channel register to each of its $D$ HDX neighbors ($k_{\min} \ge D \to \infty$) with constant
   local circuit ancilla count $M_{\max} = O(1)$ and $\eta = 1/2 - o(1)$, the quantum spectral gap
   collapses exponentially in $D$ (`2^{-\Omega(D)} \delta^2`), and at any fixed finite degree $D \ge 1$
   and $M_{\max}$ it collapses quadratically as $\delta \to 0$.

3. **Main Theorem B — Universal Fault-Soundness Conservation Across Arbitrary Bell-Diagonal Deformations**
   ([`SpectralCollapseAndConservation.lean`](SpectralCollapseAndConservation.lean),
   `universal_bell_diagonal_fault_soundness_conservation`):
   Suppose one replaces `BNZ26`'s isotropic $\delta$-gray-box weights by **arbitrary**
   vertex-dependent, anisotropic, correlated complex Bell-diagonal multipliers
   $\lambda_v : (\mathrm{Fin}(s_v + k_v) \to \mathrm{Fin}\,4) \to \mathbb{C}$ normalized by
   $\lambda_v(0) = 1$, on any nonempty finite $D$-regular interaction graph ($D \ge 1$, counted by
   incidences $\forall v,\; |\{e \mid u(e) = v\}| + |\{e \mid v(e) = v\}| = D$). Defining the exact
   single-vertex gray-box fault probability on the maximally mixed preimage ensemble by
   $p_{\mathrm{box}}(v) := \frac{S_v}{1 + S_v}$ where $S_v := \sum_{F \ne 0} |\lambda_v(F)|^2$,
   1- and 2-local consistency force
   $$0 \;\le\; \langle \Psi_{\mathrm{vac}}, H \Psi_{\mathrm{vac}} \rangle
     \;\le\; \frac{3}{2} \cdot \frac{1}{|V|} \sum_{v \in V} p_{\mathrm{box}}(v).$$
   Consequently, no Bell-diagonal gray-box modification can achieve sub-constant local teleportation
   fault rate $\mathbb{E}_v[p_{\mathrm{box}}(v)] = o(1)$ while keeping the global quantum spectral
   gap bounded away from zero on locally consistent `NO` instances.

4. **Main Theorem C — Explicit Infinite Separation Between Constant Combinatorial Gap and Exponentially Vanishing Quantum Gap**
   ([`ConcreteCliqueSeparation.lean`](ConcreteCliqueSeparation.lean),
   `bnz_clique_combinatorial_vs_quantum_gap_collapse`):
   For every $m \in \mathbb{N}$ and every $\delta > 0$, `cliqueBNZModel m δ` instantiates the
   **exact orthogonal-complement projector** `BNZ26` construction (`orthComplProjMatrix`, built via
   Mathlib's `Submodule.starProjection` on `EuclideanSpace ℂ α`) for the frustrated distributed
   2-coloring protocol on the complete graph $K_{m+3}$ ($|V| = m + 3 \ge 3$,
   $|E| = (m + 3)(m + 2)/2$, degree $D = k_{\mathrm{out}} = m + 2$, $s_{\mathrm{int}} = 0$,
   $M_{\mathrm{post}} = 0$):
   - Every local check `vertexSpinTerm v`, `edgeSpinTerm e`, and `outputSpinTerm v` is an exact
     Hermitian idempotent projector ($P^\dagger = P = P^2$) on `SpinWord M.d → ℂ`;
   - Every single vertex $v$ and every single edge $e = \{u, v\}$ is locally satisfiable
     (`clique_hWv_ker`, `clique_hWe_ker`);
   - **Global frustration and uniform combinatorial gap**: Via the global inverse tensor-product
     deformation $\Phi = (\bigotimes_v \Lambda_v^{-1}) \Psi$ (`tensorProdAct`), **every** nonzero
     state $\Psi : \mathrm{SpinWord}\;M.d \to \mathbb{C}$ ($\Psi \ne 0$, with arbitrary multi-partite
     entanglement) violates at least one edge of every triangle in $K_{m+3}$. Double-counting over
     all $\binom{m+3}{3}$ triangles yields
     $$|E| \;\le\; 3 \cdot \bigl|\{e \in E \mid M.\mathrm{edgeSpinTerm}\;e *_{\mathrm{v}} \Psi \ne 0\}\bigr|,$$
     establishing uniform combinatorial energy $M.\mathrm{combEnergyTN}\;\Psi \ge \frac{1}{6}$ under
     the `H_TN` check distribution, $M.\mathrm{combEnergyFull}\;\Psi \ge \frac{1}{12}$ under the
     full normalized $H$ check distribution, and strict quantum positivity
     $0 < \langle \Psi, M.\mathrm{hamiltonian} *_{\mathrm{v}} \Psi \rangle$ ($\ker H = \{0\}$);
   - **Simultaneous exponential quantum spectral collapse**: On the **same** Hamiltonian
     `M = cliqueBNZModel m δ`, the normalized separable Bell-vacuum product state `M.vacSpinVec`
     satisfies
     $$0 \;<\; \langle M.\mathrm{vacSpinVec},\; M.\mathrm{hamiltonian} *_{\mathrm{v}} M.\mathrm{vacSpinVec} \rangle
       \;\le\; \left(\frac{1}{2}\right)^{m+2} \left(\frac{3}{2}\delta^2 + \frac{8}{9}\delta^4\right),$$
     separating constant combinatorial soundness ($\ge 1/6$ / $\ge 1/12$) from exponentially
     vanishing true quantum ground-state energy as $m \to \infty$ (or quadratically as $\delta \to 0$)
     even with $M_{\mathrm{post}} = 0$ (closing the commuting zero-ancilla case alongside Remark 9.4).

## Model Fidelity and Scope Qualifications

1. **Exact `BNZ26` Normalization and Combinatorial Energy**:
   In `BNZ26` Sections 8.3–8.4 and 9, $H_{\mathrm{TN}} = \frac{1}{2|V|}\sum_v h_v + \frac{1}{2|E|}\sum_e h_e$
   has operator norm $\le 1$ (as a convex combination of $1/2$-weighted vertex and edge expectations)
   and $H = H_{\mathrm{TN}} + \frac{1}{|V|}\sum_v h_{\mathrm{out},v}$ has weight sum $2$ (or $1$
   after dividing by $2$). `DistributedPEPSModel.hamiltonian` formalizes
   $H = H_{\mathrm{TN}} + \frac{1}{|V|}\sum_v h_{\mathrm{out},v}$ verbatim, and
   `ConcreteCliqueSeparation.lean` proves constant combinatorial soundness under **both** the
   $H_{\mathrm{TN}}$ distribution (`combEnergyTN Ψ ≥ 1 / 6`) and the normalized full-$H$
   distribution (`combEnergyFull Ψ ≥ 1 / 12`), while the quantum Rayleigh upper bounds hold directly
   for the unnormalized sum $H$ (and a fortiori for $\frac{1}{2}H$ and $H_{\mathrm{TN}}$).
2. **Role of 1- and 2-Local Consistency**:
   Main Theorems A and B assume 1-vertex and 2-vertex local satisfiability—that no single vertex or
   single edge alone refutes the instance before global consistency across cycles/triangles is
   checked. On any distributed qPCP / HDX agreement-test `NO` instance where local 2-party views are
   individually consistent (the exact regime where gap amplification is non-trivial, instantiated
   concretely for all $d \ge 3$ in Main Theorem C), the separable Bell-vacuum state decouples all
   outgoing communication EPR halves from their intended neighbors and achieves exponentially small
   Rayleigh energy.
3. **Scope Relative to the Quantum PCP Conjecture (`OQP Problem A6`)**:
   These theorems rule out general constant-gap quantum spectral soundness for the `BNZ26` 2-local
   distributed Bell-teleportation PEPS parent + output Hamiltonian route (including Remark 9.4's
   friendly-postselection deformation and arbitrary Bell-diagonal gray-box variants with
   $\mathbb{E}_v[p_{\mathrm{box}}(v)] = o(1)$). They do **not** refute the Quantum PCP Conjecture
   itself or rule out non-teleportation / multi-vertex non-Bell-diagonal reductions whose parent
   checks prevent single-vertex Bell-vacuum decoupling.

## Module Architecture (`4` Submodules + Root Entry Point)

- **[`TruthMines/DistributedPEPSGapObstruction.lean`](../DistributedPEPSGapObstruction.lean)**:
  Public umbrella module exporting the entire formalization.
- **[`BellTeleportation.lean`](BellTeleportation.lean)**:
  Canonical 2-qubit Bell basis (`bellVec`) and Pauli teleportation frame (`pauliTwoBit`,
  `multiPauliAct`) built on `TruthMines.Core.pauliMatrix`, multi-pair Bell completeness and fiber
  Parseval identity (`sum_multiBell_fiber_normSq`), general invertible complex Bell-diagonal
  operators (`bellDiagLift`, `bellDiagLift_mul_inv`), `BNZ26` isotropic gray-box weights
  (`bnzIsotropicLam`, `sum_erase_zero_bnzIsotropicLam_normSq`), projector PSD lemmas
  (`posSemidef_and_one_sub_of_isProj`), and the kernel-witness Rayleigh contraction inequality
  (`rayleigh_le_one_sub_overlap_of_mem_ker`).
- **[`LiteralBoundaryObstruction.lean`](LiteralBoundaryObstruction.lean)**:
  Boundary non-commutativity theorem (`bnz_literal_claim81_boundary_violation`) for literal
  `BNZ26` Claim 8.1 checks, separable product-state expectation factorization
  (`vecInner_spinLift_productSpinVec`) on `TruthMines.Core` `SpinWord d`, PSD preservation under
  `spinLift` (`posSemidef_spinLift`), and frustration-free completeness of the 2-local
  vertex-internal boundary repair (`spinLift_mulVec_eq_zero_of_local_ker`).
- **[`SpectralCollapseAndConservation.lean`](SpectralCollapseAndConservation.lean)**:
  Friendly-postselection vertex deformation `deformVertexOp`, 1-vertex and 2-vertex teleportation
  preimage witnesses (`VertexPreimageData`, `EdgePreimageData`), exact Bell-Swap identity on
  contracted communication EPR halves (`edgePreimageVec_bell_swap`), 2-vertex Bell-fiber norm and
  vacuum-overlap identities, `DistributedPEPSModel` on `TruthMines.Core` `SpinOp`, **Main Theorem A**
  (`bnz_separable_vacuum_exponential_collapse`), and **Main Theorem B**
  (`universal_bell_diagonal_fault_soundness_conservation`).
- **[`ConcreteCliqueSeparation.lean`](ConcreteCliqueSeparation.lean)**:
  Exact orthogonal-complement projector matrices (`orthComplProjMatrix` via
  `Submodule.starProjection`), complete-graph port routing on $K_{m+3}$ (`CliqueEdge`,
  `neighborOfPort`, `portOfNeighbor`, `splitAtPort`), undeformed and deformed `BNZ26` local
  subspaces (`undeformedVertexSubspace`, `undeformedEdgeSubspace`, `deformedVertexSubspace`,
  `deformedEdgeSubspace`), local preimage witnesses (`clique_hWv_ker`, `clique_hWe_ker`), global
  $(m + 3)$-fold inverse deformation (`tensorProdAct`), triangle pigeonhole edge-violation counting
  (`card_cliqueEdge_le_three_mul_violated`), and **Main Theorem C**
  (`bnz_clique_combinatorial_vs_quantum_gap_collapse`).
