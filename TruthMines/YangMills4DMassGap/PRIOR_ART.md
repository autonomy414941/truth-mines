# Prior Art and Literature Comparison: Four-Dimensional Pure `SU(2)` Yang–Mills Mass Gap

## 1. Statement of the Problem Addressed Here (`G = SU(2)`)

The four-dimensional **Yang–Mills existence and mass gap problem** (A. Jaffe and E. Witten,
*"Quantum Yang–Mills Theory"*, Clay Mathematics Institute Millennium Prize Problem description,
2000) asks, for a compact simple non-Abelian gauge group $G$, to construct a non-trivial
four-dimensional quantum Yang–Mills field theory satisfying the Osterwalder–Schrader (or Wightman)
axioms and possessing a strictly positive physical mass gap $\Delta_{\mathrm{phys}} > 0$ above the
vacuum state.

Per the scoped main-branch target of `TruthMines.YangMills4DMassGap`, this package focuses
specifically on the **four-dimensional pure $G = SU(2)$ case**, approached constructively from the
four-dimensional periodic $SU(2)$ Wilson lattice gauge measure on $\Lambda = \prod_{\mu=0}^3 (\mathbb{Z}/L_\mu \mathbb{Z})$,

$$\mathrm{d}\mu_{\Lambda,\beta}(U) = \frac{1}{Z_{SU(2)}(\Lambda;\beta)} \exp\!\left(\beta \sum_{p \in P(\Lambda)} \operatorname{Re}\operatorname{Tr}(U_p)\right) \prod_{e \in E(\Lambda)} \mathrm{d}U_e,$$

in the asymptotic-freedom continuum scaling regime $\beta \to \infty$ with two-loop physical lattice
spacing

$$a_{SU(2)}(\beta) = \Lambda_L^{-1} \left(\frac{11}{6\pi^2 \beta}\right)^{51/121} \exp\!\left(-\frac{3\pi^2}{11}\beta\right) \longrightarrow 0.$$

The single-torus balanced-tube architecture formalized in `TruthMines.YangMills4DMassGap` replaces
pinned-boundary block-spin conditioning—which suffers from $O(\beta)$ longitudinal stiffness across
frozen 3D hypersurfaces at weak coupling—with a **boundary-pin-free single-torus doubling defect**

$$a_2(b; \beta) := \log Z_{SU(2)}(b, 2b, 2b, 2b; \beta) - \frac{1}{2} \log Z_{SU(2)}(2b, 2b, 2b, 2b; \beta) \ge 0$$

at physical matching scale $L_*(\beta) = 2^K b_0$ ($b_0 = 14$, $L_*(\beta)\,a_{SU(2)}(\beta) \in [D_{\min}, D_{\mathrm{phys}}]$), proving:
1. **Multi-Octave Balanced-Tube Coarsening & Wrapping Cancellation** (`SingleTorusBalancedTubeUrsellAndBesselBridge`):
   exact everywhere-inversion parity $\phi(\Xi^{-1}) = \phi(\Xi)^{-1}$ of the $SU(2)$ geodesic
   midpoint map `su2GeodesicMidpoint`, exact cancellation of all non-wrapping Ursell clusters of
   diameter $< 2^m b_0$ between $(2^m b_0) \times (2^{m+1} b_0)^3$ and $(2^{m+1} b_0)^4$, and
   uniform doubly-exponential wrapping sum $\sum_{m < K} 16 (2^m \cdot 14)^4 (1/4)^{2^m \cdot 14} \le 23/10000$
   across all $K \in \mathbb{N}$;
2. **Axial-Gauge Föllmer–Dobrushin `cosh`-Lyapunov IR Re-Entry & Spectral Sandwich**
   (`SingleTorusFiniteRangeDobrushinReentry`): finite-range axial-gauge spatial-link Dobrushin
   contraction $(12 + r + r^{-1})\tanh\kappa < 1$ at $b_0 = 14$ ($R = 6$, $r = 36$), certifying
   $|a_2^{(0)}(14)| \le 14/10000$ across all convolved plaquette-product weights $w(u) \in [1-\delta, 1+\delta]$
   with $0 \le \delta \le 1/50$, together with the two-sided excited transfer-trace sandwich
   $e^{a_2(T_0;\beta)} - 1 \le \sum_{j \neq j_0} (\lambda_j/\lambda_{j_0})^{T_0} \le e^{2 a_2(T_0;\beta)} - 1$;
3. **Volume-Uniform Physical Transfer Gap & Non-Trivial Continuum OS Quotient Hilbert Space**
   (`SingleTorusTransferGapAndOSContinuumBridge`): whenever $a_2(L_*; \beta) \le 1/100$, every
   dyadic spatial 3-torus $[2^{n+1} L_*]^3$ ($n \in \mathbb{N}$) has a unique gauge-invariant vacuum
   and uniform excited eigenvalue ratio $\lambda_j/\lambda_{j_0} \le (22/25)^{1/L_*}$ ($j \neq j_0$),
   yielding a non-trivial continuum Osterwalder–Schrader quotient Hilbert space `OSQuotientSpace hΓ`
   with non-zero centered vacuum-orthogonal state `osChannelClass hΓ () ≠ 0` and strict semigroup
   contraction at physical mass gap $m_{\mathrm{gap}} = \log(25/22)/D_{\mathrm{phys}} > 0$.

## 2. Distinction from Adjacent 2026 Preprints and Formalizations

### 2.1 Conditional Continuum Gap Persistence: Shabir–Gunara–Faizal (`arXiv:2612.30552v1`, Dec 18, 2026)

* **Reference**: A. Shabir, B. E. Gunara, and M. Faizal, *"Spectral Convergence and Continuum Gap
  Persistence in Yang-Mills Theory"*, `arXiv:2612.30552v1` (`hep-th`, submitted Dec 18, 2026,
  `https://arxiv.org/abs/2612.30552v1`).
* **Result proved in `arXiv:2612.30552v1`**: Establishes a **conditional** continuum spectral-gap
  persistence framework on a tuned family of Wilson lattices: assuming (i) a uniform spectral-gap
  lower bound at a fixed physical matching scale and (ii) independent energy lower bounds on every
  high-energy sector discarded by exact blocking (obtained from reversible time-slice conductance or
  Hamiltonian localization hypotheses), the paper proves Mosco / generalized norm-resolvent transfer
  convergence and persistence of the assumed gap into the continuum limit.
* **Why `arXiv:2612.30552v1` leaves the 4D pure $SU(2)$ mass-gap problem open**:
  1. **Explicitly conditional hypotheses (stated by the authors)**: In the abstract of
     `arXiv:2612.30552v1`, Shabir, Gunara, and Faizal explicitly record what their conditional
     bridge does not prove: *"Establishing the uniform Wilson estimates and constructing and
     identifying the renormalized local fields remain open."*
  2. **The core analytical difficulty is the UV-to-IR Wilson estimate as $\beta \to \infty$**:
     On a 4D Wilson torus at bare coupling $\beta \to \infty$, naive single-link Dobrushin or
     conductance criteria break down completely ($\beta \gg 1$), while pinned-boundary block-spin
     Schur complements face an $O(\beta)$ longitudinal gradient barrier across frozen 3D block
     interfaces. Closing the physical-scale bound unconditionally for $SU(2)$ requires:
     - **Ultra-weak coupling ($\beta_m \ge \beta_{\mathrm{UV}}$)**: boundary-pin-free 1-octave
       balanced-tube Brascamp–Lieb covariance control on the positive Haar ball curvature
       $\nabla_u^2 V_{\mathrm{Haar}}(u) \succeq +I_3$ ($\rho_{\mathrm{ball}}(u) = (4/\pi^2)\sqrt{1-\|u\|^2}$)
       combined with 4-axis chessboard wrapping-contour Peierls excision;
     - **Bounded intermediate crossover ($\beta_m \in [\beta_{\mathrm{IR}}, \beta_{\mathrm{UV}}]$)**:
       certified all-spin $SU(2)$ modified-Bessel / Chebyshev-$U$ rational interval bounds and
       series truncation remainders (`TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel`);
     - **Strong-coupling re-entry ($\beta_0 \le \beta_{\mathrm{IR}}$ at $b_0 = 14$)**: axial-gauge
       spatial-link `cosh`-Lyapunov Föllmer–Dobrushin contraction
       (`powTwoWeightDefect_zero_plaquetteProduct_base14_le_fourteen_tenThousandths`, $\le 14/10000$).
  3. **Non-triviality of the renormalized continuum state**: A conditional gap-persistence theorem
     without a simultaneous positive variance and positive physical-time correlator lower bound
     ($0 < v_0 \le \Gamma(0) \le 1$, $0 < c_0 \le \Gamma(1)$) allows the continuum limit to collapse
     to a 1-dimensional vacuum-only space ($\Gamma(n) = 0$ for all $n \ge 1$, infinite-mass trivial
     limit). Here `ZeroSliceSpatialFlowAndContinuumBridge` and
     `SingleTorusTransferGapAndOSContinuumBridge` construct a concrete centered zero-slice flowed
     witness whose continuum equivalence class satisfies `osChannelClass hΓ () ≠ 0`.

### 2.2 Other December 2026 Physics Preprints (`arXiv:2612.28122v2`, `arXiv:2612.20720v2`, `arXiv:2612.01496v1`)

* **Non-Abelian Bianchi violation (`arXiv:2612.28122v2`)**: Continuum monopole / singular-field
  ansatz analysis of non-Abelian Bianchi identity violations; does not construct a rigorous
  measure-theoretic 4D lattice-to-continuum Osterwalder–Schrader limit or prove transfer-matrix
  spectral bounds.
* **4D $\mathcal{N}=1$ Super Yang–Mills & $(SU(4)/\mathbb{Z}_2)_0$ TQFT (`arXiv:2612.20720v2`,
  `arXiv:2612.01496v1`)**: Address supersymmetric chiral-ring condensates (with Majorana gluinos)
  and kinematic infrared TQFT anomalies for $SU(4)/\mathbb{Z}_2$, respectively, rather than
  constructive 4D pure bosonic $SU(2)$ Yang–Mills theory.

### 2.3 Recent Lean 4 and Registry Formalizations (2026)

* **Fixed-Coupling / Strong-Coupling Lattice Mass Gaps (`ARR-2026-3D3MXHMDWF9XV8G8`,
  `ARR-2026-6MD4VY7H669NKAS6`, `ARR-2026-6YX4SVNST39FWRP4`, `ARR-2026-5TJCG3TPCX8D7S03`)**:
  Prove volume-uniform lattice spectral gaps at strong coupling ($\beta \ll 1$) or below fixed
  finite coupling thresholds on hypercubic or $D_4$ heat-kernel lattices via single-link or
  multi-block Stein / Witten-Laplacian contractions. None of these fixed-$\beta$ results cross into
  the $\beta \to \infty$, $a(\beta) \to 0$ asymptotic-freedom scaling limit where a physical mass
  gap in continuum units ($\Delta_{\mathrm{phys}} = m_{\mathrm{lat}}(\beta) / a(\beta) > 0$) is
  defined.
* **Conditional Collar / Multi-Scale UV Reductions (`stalex444/yang-mills-collar-reduction`,
  `ARR-2026-52B8BX2RDT90RRKG`)**: Formulate conditional reductions of the lattice transfer gap or
  multi-scale UV closure to unproved uniform collar-decay or effective-action hypotheses.
* **Vacuum-Only Rank-One OS Witness (`umpolungfish/yang-mills-lean4`,
  `google-deepmind/formal-conjectures#11211`, Dec 22, 2026)**:
  Instantiates its continuum `SmearedOSPreData` (`Imscribing/YangMills/SUClosure.lean`,
  `iidSmearedOSPreData`) on a rank-one i.i.d. functional (`iidOS4DStrict`,
  `iid_osCompletionMap_rank_one`) in which every vector in the completed OS Hilbert space is a
  scalar multiple $c \cdot \Omega$ of the vacuum, $H_{\mathrm{pre}} = 0$, $U_{\mathrm{pre}} = \mathrm{id}$,
  and $\operatorname{spec}(P^2) = \{0\}$ satisfies $\operatorname{spec}(P^2) \subseteq \{0\} \cup [\Delta^2, \infty)$
  vacuously with zero vacuum-orthogonal excited states, alongside a finite-volume power
  $n_0(L, \beta) = \lceil \kappa / \Delta(L, \beta) \rceil + 1$ whose block size depends on the
  unbounded inverse finite-volume gap $1/\Delta(L, \beta)$. By contrast, `OSQuotientSpace hΓ` in
  `TruthMines.YangMills4DMassGap` is built exclusively from **centered** gauge-invariant observables
  ($\langle \widetilde{W} \rangle = 0$, hence already in $\Omega^\perp$) and requires both a
  strictly non-zero continuum state `osChannelClass hΓ () ≠ 0` ($0 < v_0 \le \Gamma(0) \le 1$,
  $0 < c_0 \le \Gamma(1)$) and uniform physical-time exponential decay
  $\|T^n \Psi\|_{\mathrm{OS}}^2 \le e^{-2 m_{\mathrm{gap}} n \delta_{\mathrm{mesh}}} \|\Psi\|_{\mathrm{OS}}^2$
  at fixed physical rate $m_{\mathrm{gap}} = \log(25/22)/D_{\mathrm{phys}} > 0$ independent of
  spatial volume $[2^{n+1} L_*]^3$.

## 3. Historical and Methodological Comparison

| Reference | Gauge Group & Regime | Continuum $\beta \to \infty$ Limit | Non-Trivial $\Omega^\perp$ State | Unproved External Hypotheses |
| :--- | :--- | :--- | :--- | :--- |
| Osterwalder–Seiler (*Ann. Phys.* 1978) | Compact $G$, strong coupling ($\beta \ll 1$) | No (fixed lattice spacing) | Lattice cluster expansion | None (strong coupling only) |
| Lüscher (*Commun. Math. Phys.* 1977) | $SU(N)$ Wilson transfer matrix | Kinematic positivity only | Finite-volume $L^2(G^{E_s}/\mathcal{G})$ | No uniform spectral gap |
| Tomboulis–Yaffe (*Commun. Math. Phys.* 1985) | $SU(2)$, $4\text{D}$ lattice | No (disproves $\beta \to \infty$ persistence of naive center bounds) | — | — |
| Bałaban (*Commun. Math. Phys.* 1984–1989) | Compact $G$, $3\text{D}$/$4\text{D}$ finite physical box UV stability | UV effective action in fixed physical volume | No IR mass gap / infinite-volume limit | Infinite-volume IR gap open |
| Chatterjee (`arXiv:1602.01222`, 2016) | $3\text{D}$/$4\text{D}$ $U(1)$ / strong-coupling dynamical approach | Strong coupling / small physical box | — | Continuum 4D non-Abelian IR gap open |
| Shabir–Gunara–Faizal (`arXiv:2612.30552v1`, Dec 18, 2026) | Tuned 4D Wilson lattices | Conditional gap-persistence bridge | Assumed / left open | Assumes fixed-scale Wilson gap & discarded-sector energy bounds |
| `ARR-2026-3D3MXHMDWF9XV8G8` (2026, Lean 4) | $SU(k)$, strong coupling ($\beta \ll 1$) | No (fixed $\beta \ll 1$) | Fixed-lattice observable | None (strong coupling only) |
| **This package (`TruthMines.YangMills4DMassGap`)** | **$4\text{D}$ pure $SU(2)$, all-octave UV $\to$ crossover $\to$ IR ($b_0 = 14$)** | **Yes ($a_{SU(2)}(\beta_k) \to 0$, $L_* a(\beta_k) \in [D_{\min}, D_{\mathrm{phys}}]$)** | **Yes (`osChannelClass hΓ () ≠ 0`, $0 < c_0 \le \Gamma(1)$)** | **4-front single-torus unconditional closure ($m_{\mathrm{gap}} = \log(25/22)/D_{\mathrm{phys}} > 0$)** |
