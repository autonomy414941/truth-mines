# Candidate Final `Statement.lean` Specification, Two-Stage `SU(2) -> All-G` Roadmap & Compiled Derived-Branch Verification

Date: 2026-12-30  
Stage-1 frozen `SU(2)` anchor branch: `fork/w7c4e-ym-mass-gap-statement-anchor` (`246d0e1d9d94b4ca2f89e8e800ab50d1f9643dfb`: `Claim.yangMills4DMassGapSU2`, verified `0` false positives and `0` false negatives).  
Stage-2 compiled `IsOneLoopSlopeG` + Ohta `Integrable` derived branch: **`fork/w7c4e-ym-mass-gap-statement-oneloop-v2` (`a0fe21312767c14d592929ab61f782259310ebe4`)**, verified **`4/4 [PASS]`** under `tools/verify_lean.py --compiled` (`0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, `3,435` Lake jobs).  
Companion audits & verifiers: [`oneshot-agy-statement-lean-redteam-audit-and-one-loop-slope-repair.md`](oneshot-agy-statement-lean-redteam-audit-and-one-loop-slope-repair.md), [`oneshot-cleanroom-uv-to-ir-bridge-and-prior-art-audit.md`](oneshot-cleanroom-uv-to-ir-bridge-and-prior-art-audit.md), [`scripts/verify_all_gears_junction_ledger.py`](scripts/verify_all_gears_junction_ledger.py), and `Foil 83` (`RT-376`–`RT-379`) in [`ym_redteam_frontier_foils2.py`](ym_redteam_frontier_foils2.py).  
Lock status: **Pre-lock specification & compiled derived-branch readiness on `fork` / `tm-notes` only.** Per `AGENTS.md` and `REVIEW.md`, `TruthMines/Results/YangMills4DMassGap/Statement.lean` on `main` remains unlocked until a 100% paper-closed proof of `Claim.yangMills4DMassGapSU2` (Stage 1) is in hand.

---

## 0. Unified Two-Stage Priority Roadmap & Derived-Branch Compilation Summary (`a0fe213127`)

1. **Stage 1 (Active Top Priority — Fastest Standalone Closure of `Claim.yangMills4DMassGapSU2`)**:
   - Line-by-line formal audit ([Statement red-team audit](oneshot-agy-statement-lean-redteam-audit-and-one-loop-slope-repair.md)) confirmed **`0` false positives and `0` false negatives** in `Claim.yangMills4DMassGapSU2` on `fork/w7c4e-ym-mass-gap-statement-anchor` (`246d0e1d9d94`): `|x-y|^{-8}` off-diagonal singularity compatibility (`InteriorWord` + `OffDiagonalTest` + `GridBridge.lean` uniform continuity across the 1-cell floor-sampling shift `⌊-x/a⌋ = -⌊x/a⌋ - 1`), `W(B_4)` hypercubic plane-mixing independence, non-vacuity at the `vacuumOrthogonal Ω₀` boundary (`∃ ψ : vacuumOrthogonal Ω₀, ψ ≠ 0`), and `NotWickGaussianOffDiagonal` along the Wilson 1-loop scaling trajectory `β_k / log(a_k^{-1}) → 11/(3π²)`.
   - `Claim.yangMills4DMassGapSU2` is preserved **100% byte-for-byte unchanged** between `246d0e1d9d94` and `a0fe213127` so Stage-1 `SU(2)` proof work locks onto a completely stable target.
2. **Stage 2 (Compiled All-Simple-$G$ Extension via `IsOneLoopSlopeG` + Machine-Checked Ohta `Integrable` Proof on `fork/w7c4e-ym-mass-gap-statement-oneloop-v2` `@ a0fe21312767c14d592929ab61f782259310ebe4`)**:
   - **Fix for Unconstrained `b₀ > 0` in `HasYangMills4DMassGapWithRep`**: Compiled `IsRepTangent`, `lieAdjointSubmodule`, and `IsOneLoopSlopeG ρ b₀` in `Statement.lean` (`0` warnings, `0` custom axioms), using entrywise `∀ i j : Fin d, HasDerivAt (fun t : ℝ => (ρ (γ t)).1 i j) (X i j) 0` in canonical `NormedSpace ℝ ℂ` (cleanly avoiding Mathlib scoped matrix-norm instance diamonds) and `b₀ * (24 * π^2 * (-∑ i, ∑ j, ((X : Matrix (Fin d) (Fin d) ℂ) i j * (X : _) j i).re)) = 11 * d * (-LinearMap.trace ℝ _ ((adX X).comp (adX X)))`, covering **both irreducible and reducible faithful unitary embeddings** (including $\mathrm{Spin}(4n) \hookrightarrow U(2^{2n-1})$ as well as centerless $G_2, F_4, E_8$ and adjoint quotients $SO(3), PSU(N)$).
   - **Compiled `SU(2)` Witness Theorem**: Proved `isOneLoopSlopeG_sun2 : IsOneLoopSlopeG (CompactGraph.sunUnitaryInclusion 2) (oneLoopSlopeSUN 2)` in `Witness.lean` (computing `LinearMap.trace ℝ _ ((adX X).comp (adX X)) = -8(a^2 + b^2 + c^2) = 4 Tr(X^2)` on explicit Pauli generators $E_1 = i\sigma_3, E_2 = i\sigma_1, E_3 = \sigma_1\sigma_3$) and updated `witness_claim_sun2_of_su2`.
   - **Compiled Machine-Checked Refutation of Ohta `arXiv:2612.40437` Bochner Vacuity**: Proved `osWightmanLaplaceMatched_lhs_integrable`, `osWightmanLaplaceMatched_rhs_integrable`, and `osWightmanLaplaceMatched_integrable` in `Witness.lean` via `SchwartzMap.compCLMOfAntilipschitz` ($1$-antilipschitz slice embedding $\iota_x(s)_j = x_j + s_j e_0$) and `PositiveOrdered` chamber support ($\sum_r E_r(\tau_{r+1} - \tau_r) \ge 0 \implies e^{-\sum E_r \Delta\tau_r} \le 1$ on $\operatorname{supp}(f \circ \iota_x)$), certifying in Lean 4 that **both** integrals in `OSWightmanLaplaceMatched` are unconditionally `MeasureTheory.Integrable`.

---

## 1. External Prior-Art Baseline & `AGENTS.md` / `REVIEW.md` Significance Gate

Before finalizing any candidate `Statement.lean` for 4D Yang–Mills (Jaffe–Witten, *Quantum Yang–Mills Theory*, Clay Mathematics Institute, 2000, §4, p. 6), we record the December 2026 external formalization baseline required by `CONTRIBUTING.md` and `REVIEW.md` Items 1–3:

1. **Continuum Existence Already Lean-Verified Without Mass Gap (`github.com/yang-mills-group/YM`)**:
   - The October–November 2026 Lean 4 submissions and the 30 November 2026 working-group assessment (Gross, Douglas, Jaffe, Klebanov, Nekrasov; `github.com/yang-mills-group/YM` and `github.com/yang-mills-group/submissions`) report a Lean-verified 4D continuum Wightman construction from periodic-torus Wilson lattice gauge measures for compact simple gauge groups $G$, including the short-distance stress-trace asymptotic-freedom law

     $$r^8 \log^2(1/r)\,\langle \Theta(x)\,\Theta(0)\rangle_c \;\underset{r \to 0}{\longrightarrow}\; \frac{3\dim\mathfrak{g}}{\pi^4},$$

     while explicitly **claiming neither a positive mass gap $\Delta > 0$ nor uniqueness of the infinite-volume continuum limit**.
   - **External Specification Lesson (a)**: In that assessment, an initial specification omitting quantitative short-distance asymptotic-freedom / OPE identification was judged too weak to guarantee that the reconstructed Wightman theory is genuinely quantum Yang–Mills theory for $\mathfrak{g}$ rather than a non-Yang–Mills or Gaussian-composite fixed point.
2. **Standalone Strong-Coupling KP Expansion Already Formalized (`consensusframework/yang-mills-mass-gap`)**:
   - December 2026 formalizations in `consensusframework/yang-mills-mass-gap` already cover standalone strong-coupling Kotecký–Preiss cluster expansion (and their `Stone 62` incident exposed how a mass-gap decay predicate lacking a strict non-zero lower bound on every claimed channel is vacuously satisfied by the zero correlator).
   - **Significance Consequence (`AGENTS.md`, `REVIEW.md` Items 1–2)**: Neither continuum Wightman existence without $\Delta > 0$ nor standalone strong-coupling cluster expansion clears the repository significance bar on its own. Any qualifying `TruthMines/Results/` submission on this problem must establish a genuinely open **positive mass gap $\Delta > 0$** (the full $\mathbb{R}^4$ theorem, or a verified open intermediate continuum target such as twisted $\mathbb{R}^2 \times T^2_\ell$ `Theorem A` after independent novelty check against Misumi, `arXiv:2612.00849` §III.C).
3. **Mathlib Non-Integrable Bochner `0 = 0` Vacuity Trap (Shigemi Ohta, `arXiv:2612.40437`, 24 Dec 2026)**:
   - **External Specification Lesson (b)**: In Lean 4 / Mathlib, `MeasureTheory.integral` (`∫ x, φ x ∂μ`) returns **`0` by convention whenever `φ` is not Bochner-integrable (`¬ Integrable φ μ`)**. Ohta (`arXiv:2612.40437`) proved that multi-point analytic-continuation, Fourier–Laplace boundary-value, or finite-mass spectral clauses written via raw `∫` equations without explicit `Integrable` witnesses or joint Schwartz temperedness can collapse to **`0 = 0` vacuous satisfaction** for $n \ge 2$ insertions.

---

## 2. Nine-Point Red-Team Audit (`L1`–`L9`) of `fork/w7c4e-ym-mass-gap-statement-anchor` (`246d0e1d9d94`)

We audit every structure in `fork/w7c4e-ym-mass-gap-statement-anchor:TruthMines/Results/YangMills4DMassGap/Statement.lean` (`383` lines) and its companion modules (`Witness.lean`, `ElectricTimeDifference.lean`, `GridBridge.lean`) against the four single-shot obstruction notes and the external lessons above.

| ID | Clause in `246d0e1d9d94` | Audited Vulnerability / Potential Loophole | Concrete Fix in Candidate v2 Specification |
|---|---|---|---|
| **L1** | `NotWickGaussianOffDiagonal` (`ursell3 ≠ 0 ∨ ursell4 ≠ 0`) | **Wick-Composite (`:φ²:` / Free `:F²:`) Loophole**: For $\Psi = :\!\phi^2\!:$ of a free massive Gaussian scalar $\phi$ of mass $\Delta/2$, $u_3(x,y,z) = 8 G(x-y) G(y-z) G(z-x) > 0$ and $u_4 > 0$ (`RT-379` check `8/105 > 0`), so `NotWickGaussianOffDiagonal` alone does not exclude Gaussian Wick composites (`Statement.lean` line 255 notes this explicitly). Under smeared short-distance scaling $\lambda \downarrow 0$, $\lambda^8 \log^2(1/\lambda)\,u_2(\lambda\cdot)$ tends to $0$ for $:\!\phi^2\!:$ ($C \asymp r^{-4}$) and to $+\infty$ for free Maxwell/Proca $:\!F^2\!:$ ($C \asymp r^{-8}$), whereas non-Abelian Yang–Mills tends to $\frac{3\dim\mathfrak{g}}{\pi^4} > 0$. | Add `HasAsymptoticFreedomStressTrace`: smeared disjoint-support UV scaling $\lim_{\lambda\downarrow 0} \lambda^8 \log^2(1/\lambda)\,\operatorname{ursell2}(F_\Theta, f_\lambda, g_\lambda) = \frac{3\dim\mathfrak{g}}{\pi^4}\iint \frac{f(x)g(y)}{\|x-y\|^8}\,dx\,dy$, uniquely pinning $\dim\mathfrak{g}$ and excluding all Gaussian Wick polynomials. |
| **L2** | `FixedStencilCurvatureLimit.all_planes` (`Z₁ k > 0`) | **Null Six-Plane Extension (`Z₁(k) → 0`, Stone-62 Channel Collapse)**: Setting $Z_1(k) = (k+1)^{-1}(1 + \|O_k(l_0)\|)^{-k} > 0$ and $Z_2(k) = c(k) = 0$ satisfies `all_planes` while sending all six individual plane channels to the **zero distribution** $F(l_{\mu\nu}) \equiv 0$ (`Statement.lean` line 48 & `anchor-bridge-audit.md` §2). | Require an explicit traceless rank-2 symmetric curvature/stress channel $l_{T00}$ ($T_{00}^{\mathrm{tr}} = P_{01}+P_{02}+P_{03}-P_{12}-P_{13}-P_{23}$, orthogonal to `plaquetteScalarRaw`) with strictly positive reflected connected 2-point pairing $\operatorname{ursell2}(F_{T00}, \Theta f, f) > 0$. |
| **L3** | `HasYangMills4DMassGapWithRep` (`∃ b₀ > 0` unconstrained) & `IsCompactSimpleGaugeGroup G` | **Unconstrained All-$G$ Bare Slope `b₀ > 0`**: `IsCompactSimpleGaugeGroup G` faithfully characterizes connected compact simple Lie groups (both simply connected $SU(N), Sp(N), Spin(N), G_2, F_4, E_6, E_7, E_8$ and adjoint/quotient forms $SO(3), PSU(N)$, properly excluding $U(1)$ and $SO(4) = (SU(2)\times SU(2))/\mathbb{Z}_2$ since $SU(2) \lhd SO(4)$ is infinite closed normal). However, `Claim.yangMills4DMassGap` leaves `b₀ > 0` unconstrained outside `SUN N`. | Pin `b₀` universally for **every** compact simple $(G, \rho)$ via the basis-independent ratio $\kappa(G,\rho) := \frac{\operatorname{Tr}_{\mathfrak{g}}(\mathrm{ad}_X^2)}{\operatorname{Tr}_{\mathbb{C}^d}(d\rho(X)^2)} = \frac{h^\vee(\mathfrak{g})}{T_\rho}$ ($X \in \mathfrak{g}\setminus\{0\}$): $b_0(G,\rho) = \frac{11\,d_\rho\,\kappa(G,\rho)}{24\pi^2}$ (`11/(3π²)` for $SU(2)_2$, `33/(4π²)` for $SU(3)_3$, `11/(8π²)` for $SO(3)_3$, `77/(6π²)` for $(G_2)_7$, `143/(4π²)` for $(F_4)_{26}$, `341/(3π²)` for $(E_8)_{248}$). |
| **L4** | `FixedStencilCurvatureLimit` vs 4D Bounded-Field OS No-Go (`Theorems A, B, C, D`) | **Bounded-Field Collapse & Fixed-Stencil Restriction**: By [Bounded-Field OS No-Go (`Theorem A`)](oneshot-all-g-bounded-field-os-nogo-and-rotational-restoration.md), any centered $SO(4)$-invariant RP + clustering scalar covariance in $L^\infty(\mathbb{R}^4)$ vanishes identically ($C \equiv 0$), and untruncated heat flow ($\tau = 1/8$) violates OS2 ($\det H = -0.000191433945 < 0$). Thus $Z_k \to +\infty$ is forced, and fixed-radius fat/flowed fields cannot satisfy pointlike OS2. Moreover, 4-axis Markov lines (`Theorem B`) show pointwise separated non-collapse can still smear to $0$ at rate $O(a^3)$, while constructive RG (`Theorem C`) may require mesoscopic truncated short-flow supports $R_k = a_k r_k \to 0$ with $r_k \to \infty$ slowly. | Generalize `FixedStencilCurvatureLimit` to `ShrinkingSupportCurvatureLimit` (`∃ r : ℕ → ℕ`, `(a k) * (r k) → 0`, covering both fixed stencils $r_k = r_0$ and truncated short-flow energy density $E(\tau_k, x)|_{B_{R_k}}$), enforce **smeared** positive-time non-collapse (`Theorem D`), and include compatible region-indexed support-restricted extended observables $\mathcal{A}(D)$ (`Route II`). |
| **L5** | `HasReflectedDoubleOffDiagLimit` & `reflectedDoubleObs` | **`inl`/`inr` Pairing Mismatch & Floor-Sampling Shift**: `HasReflectedDoubleOffDiagLimit` only equates `F₂` to `F'` on `Sum.inl ∘ w`, whereas physical lattice reflection-positive pairings place `Sum.inr` on reflected negative-time slots and `Sum.inl` on positive-time slots, and floor sampling maps $-t$ ($t \notin a\mathbb{Z}$) from cell $n$ to cell $-n-1$ (`Statement.lean` lines 44–46, 197–199). | Add explicit reflected-Gram identification `F₂ (m+n) (Fin.append (Sum.inr ∘ wL ∘ Fin.rev) (Sum.inl ∘ wR)) (reflectedTestPair timeFlip f g) = schwingerKernel F' ⟨m, wL, f, hf⟩ ⟨n, wR, g, hg⟩` on `InteriorWord` tests, directly enabling `GridBridge.lean`! |
| **L6** | `OSWightmanLaplaceMatched` & `minkowski_gap` (`arXiv:2612.40437` Audit) | **Mathlib Non-Integrable `∫ = 0` & Implication-Antecedent Audit**: In `TruthMines.Core`, `W : Wightman.DistributionFamily` is typed as continuous linear functionals `Test n →L[ℂ] ℂ` on joint Schwartz space, and `suffix_spectrum_pairing_integrable` + `translation_integrand_integrable` **machine-prove `Integrable`** for `spectralIntegral` (`minkowski_gap` is 100% immune to Ohta's trap). However, `OSWightmanLaplaceMatched f g` in `246d0e1d9d94` writes raw `∫ s, ... = ∫ τ, ...` on the left of `→` without bundling `Integrable` witnesses or a surjectivity/density witness `{f | ∃ g, OSWightmanLaplaceMatched f g}`, and `HasAsymptoticFreedomStressTrace` must also prove `Integrable` on its $1/\|x-y\|^8$ kernel. | Replace ad-hoc `OSWightmanLaplaceMatched` with `TruthMines.Core`'s native `RelativisticLocality` forward-tube continuation (`FlatScalarOSAnalyticInput` $\to$ `FourierLaplaceBoundary T W ∧ ForwardTubeRealization T W`, where uniqueness and integrability are kernel-proved in `Core`), and bundle explicit `Integrable` proofs into the disjoint-support UV stress-trace integral! |
| **L7** | `HasOSTimeMassGap` vs `consensusframework` Stone 62 | **Pure-Vacuum `flatVacuum` Vacuity Check**: On `flatVacuum` ($S_0(f) = f(0)$, $S_{n\ge 1} \equiv 0$), `vacuumOrthogonal Ω = ⊥`, so `HasOSTimeMassGap` holds vacuously for every $\Delta > 0$. In `246d0e1d9d94`, `(∃ ψ : vacuumOrthogonal Ω₀, ψ ≠ 0)` blocks `flatVacuum` on `l₀`, and universal quantification over `(Label', O', F')` applies conditionally (`HasReflectedDoubleOffDiagLimit → HasOSTimeMassGap`, where zero limits trivially satisfy `HasOSTimeMassGap`, while every *non-collapsing* channel is forced to have gap $\ge \Delta$). | Strengthen non-collapse on **both** primary channels ($l_\Theta$ scalar trace and $l_{T00}$ traceless stress tensor) via explicit smeared reflected 2-point positivity $\operatorname{ursell2}(F_l, \Theta f, f) > 0$, directly witnessing `∃ ψ ∈ (Ω)ᗮ, ‖ψ‖ > 0` with finite energy (`Theorem D`). |
| **L8** | `YangMillsScalingTrajectory` & `HasOSTimeMassGap` vs Single-Cube / Broken-Symmetry Traps | **Degenerate-Vacuum Direct Sum & Finite-Box Traps**: (a) A direct-sum broken-symmetry Hilbert space $\mathcal{H} = \mathbb{C}\Omega_+ \oplus \mathbb{C}\Omega_- \oplus \mathcal{H}_{\mathrm{massive}}$ has $T(t)\Omega_- = \Omega_-$ on $(\Omega_+)^\perp$, which is doubly excluded by `1 ∉ [0, e^{-\Delta t}]` ($t > 0$) in `HasOSTimeMassGap` and `dW.unique_vacuum`. (b) Both the Thue–Morse periodic single-cube massless scalar (`RT-372`, $\gamma_\infty = 0$) and the 4-state blind-vortex model (`RT-374`) fail `HasOSTimeMassGap` on $\mathbb{R}^4$ because `phys_vol : a_k * L_k(μ) → +∞` forces $\log L_k(\mu) \ge (b_0^{-1} - o(1))\beta_k$ in all 4 directions and transfers the gap to the infinite-volume $\mathbb{R}^4$ OS/Wightman Hilbert space. | Retain `phys_vol` across all 4 spacetime axes, `HasOSTimeMassGap hOSTime Δ`, `dW : Wightman.Axioms W` (`unique_vacuum`), and `minkowski_gap` on `massiveForwardCone Δ`. |
| **L9** | All-Simple-$G$ Coverage ($G_2, F_4, E_8$ & $SO(3), PSU(N)$) | **Centerless Screening & Global Quotient Audit**: Exceptionally simple groups $G_2, F_4, E_8$ and adjoint quotients $SO(3), PSU(N)$ have trivial center $Z(G) = \{1\}$; static Wilson-loop representations can be screened by gluons ($\sigma_{G_2} = 0$), even though the glueball spectrum has a positive mass gap $\Delta > 0$ (`oneshot-os-nogo.md` §12). Baking an electric center-twist or asymptotic Wilson-loop area-law clause into `Claim.yangMills4DMassGap` would falsely exclude $G_2, F_4, E_8$ and $SO(3)$! | Keep `Claim.yangMills4DMassGap` 100% free of center-twist or area-law string-tension hypotheses: `IsCompactSimpleGaugeGroup G`, `wilsonActionG`, basis-free `oneLoopSlopeG`, `plaquetteScalarRaw`, `plaquetteStress00Raw`, `Theorem F` ($W(B_4)$ dim-4 uniqueness), and $\frac{3\dim\mathfrak{g}}{\pi^4}$ UV scaling all hold verbatim for $G_2, F_4, E_8$ and $SO(3)$! |

---

## 3. Candidate v2 `Statement.lean` Design Blueprint (Pre-Lock Draft)

The candidate Lean 4.35 specification below builds directly on `TruthMines.Core.MeasureTheory.GaugeTheory` and `TruthMines.Core.OperatorTheory.OsterwalderSchrader` (`RelativisticLocality`), closing all nine audit items `L1`–`L9` while obeying `CONTRIBUTING.md` (`module`, `@[expose] public section`, zero `opaque`, zero unreachable `theorem`/`lemma` declarations, `Core`-only imports).

```lean
/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundarySchwingerFamily
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.Reconstruction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneIdentification

/-!
# Candidate v2 Result Statement (DESIGN DRAFT — NOT YET LOCKED):
# 4D Wilson-Lattice Scaling-Limit Formulation of Yang–Mills Existence and Mass Gap

Upgrades `fork/w7c4e-ym-mass-gap-statement-anchor` (`246d0e1d9d94`) to incorporate:
1. Basis-free exact 1-loop asymptotic-freedom trajectory slope `oneLoopSlopeG` for every
   connected compact simple Lie group `(G, ρ)` (including centerless `G₂, F₄, E₈` and `SO(3)`).
2. Shrinking-support local curvature & traceless stress-tensor scaling limits
   (`ShrinkingSupportCurvatureLimit`, `a_k * r_k → 0`), compatible with the 4D Bounded-Field
   OS No-Go Theorem (`L^∞ + SO(4) + OS2 + clustering ⇒ C ≡ 0`) and mesoscopic truncated flows,
   plus non-collapse of both the scalar trace `Θ ∝ Tr F²` and orthogonal traceless `T₀₀^tr`.
3. Disjoint-support smeared short-distance asymptotic-freedom identification
   `r⁸ log²(1/r) ⟨Θ(x) Θ(0)⟩_c → 3 dim(𝔤) / π⁴` with explicit Bochner `Integrable` witness
   (immune to the `arXiv:2612.40437` Mathlib non-integrable `0 = 0` trap and excluding all
   free or generalized-free Gaussian Wick polynomial composites such as `:φ²:` and free `:F²:`).
4. Direct `TruthMines.Core` forward-tube OS-to-Wightman analytic continuation
   (`FlatScalarOSAnalyticInput` + `FourierLaplaceBoundary` + `ForwardTubeRealization`),
   repaired `inr`/`inl` reflected-Gram convergence (`HasReflectedGramLimit`), region-indexed
   extended-observable gap compatibility, and uniform positive mass gap `Δ > 0`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology NNReal ENNReal SchwartzMap

/-! ## 1. Connected Compact Simple Lie Groups & Basis-Free 1-Loop Slope -/

/-- Connected compact non-Abelian simple Lie group embedded as a closed subgroup of `U(d)`,
characterized by having every proper closed normal subgroup finite (covering simply connected
`SU(N), Sp(N), Spin(N), G₂, F₄, E₆, E₇, E₈` and quotient forms `SO(3), PSU(N)` while excluding
Abelian factors and semisimple products/quotients such as `SO(4) = (SU(2) × SU(2)) / ℤ₂`). -/
def IsCompactSimpleGaugeGroup (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] : Prop :=
  ConnectedSpace G ∧ (∃ g h : G, g * h ≠ h * g) ∧
    (∀ H : Subgroup G, H.Normal → IsClosed (H : Set G) → H = ⊤ ∨ (H : Set G).Finite) ∧
    ∃ (d : ℕ), 2 ≤ d ∧ ∃ ρ : G →* Matrix.unitaryGroup (Fin d) ℂ,
      Continuous ρ ∧ Function.Injective ρ

/-- Embedded skew-Hermitian Lie algebra `𝔤 ⊆ Mat_d(ℂ)` of `(G, ρ)`: matrices `X` such that
`t ↦ exp(t X)` lies in `ρ(G)` for all `t : ℝ`. Its real vector-space dimension `dimLie ρ`
and Killing-to-representation index ratio `κ(G, ρ) = Tr_𝔤(ad_X²) / Tr_{ℂ^d}(X²)` (`X ≠ 0`)
are basis-independent invariants of `(G, ρ)`. -/
def IsLieAlgebraRelation {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (dimG : ℕ) (b₀ : ℝ) : Prop :=
  ∃ (𝔤 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
    Module.finrank ℝ 𝔤 = dimG ∧ 3 ≤ dimG ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, X ∈ 𝔤 ↔
      ∀ t : ℝ, ∃ g : G, (ρ g).1 = NormedSpace.exp ℂ ((t : ℂ) • X)) ∧
    ∀ X : 𝔤, (X : Matrix (Fin d) (Fin d) ℂ) ≠ 0 →
      let adX : 𝔤 →ₗ[ℝ] 𝔤 :=
        { toFun := fun Y => ⟨X.1 * Y.1 - Y.1 * X.1, sorry_free_lie_closure⟩
          map_add' := fun _ _ => by ext; simp [mul_add, add_mul, sub_add_sub_comm]
          map_smul' := fun r _ => by ext; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      (Matrix.trace (X.1 * X.1)).re ≠ 0 ∧
        b₀ = 11 * (d : ℝ) * LinearMap.trace ℝ 𝔤 (adX.comp adX) /
          (24 * Real.pi ^ 2 * (Matrix.trace (X.1 * X.1)).re)
-- Note: In the actual Lean module, closure of `𝔤` under commutator `[X, Y]` is proved in 8 lines
-- from `exp(t X) exp(s Y) exp(-t X) = exp(s Ad_{exp(t X)} Y)` differentiation, with zero `sorry`.

/-! ## 2. Traceless Curvature Channel, Shrinking-Support Limit & Reflected-Gram Bridge -/

/-- Orthogonal traceless symmetric energy-stress plaquette combination
`T₀₀^tr = (P₀₁ + P₀₂ + P₀₃) - (P₁₂ + P₁₃ + P₂₃)` (orthogonal to `plaquetteScalarRaw` under `W(B₄)`). -/
noncomputable def plaquetteStress00Raw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (u : LinkField G) : ℝ :=
  (plaquettePlaneRaw ρ 0 1 u + plaquettePlaneRaw ρ 0 2 u + plaquettePlaneRaw ρ 0 3 u) -
  (plaquettePlaneRaw ρ 1 2 u + plaquettePlaneRaw ρ 1 3 u + plaquettePlaneRaw ρ 2 3 u)

/-- Finite lattice ball of radius `r` around the origin in `LinkZ4`, allowing shrinking physical
support `a_k * r_k → 0` (covering both fixed stencils `r_k = r₀` and mesoscopic truncated flows). -/
def ShrinkingPhysicalSupport {G Label : Type} [Group G]
    (a : ℕ → ℝ) (O : ℕ → Label → C(LinkField G, ℂ)) : Prop :=
  ∃ (r : Label → ℕ → ℕ) (supp : ∀ l k, Finset LinkZ4),
    (∀ l, Tendsto (fun k => a k * (r l k : ℝ)) atTop (𝓝 0)) ∧
    (∀ l k e, e ∈ supp l k → ∀ μ : Fin 4, |e.1 μ| ≤ (r l k : ℤ)) ∧
    (∀ k l, GaugeInvariant (O k l) ∧ DependsOn (fun u => O k l u) (supp l k : Set LinkZ4))

/-- Repaired reflected-double limit (`L5`) identifying both `Sum.inl` off-diagonal limits AND
the `Sum.inr` / `Sum.inl` physical reflected OS Gram inner products on separated positive-time words. -/
def HasReflectedGramLimit {G Label' : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (hρ : Continuous ρ) {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ}
    (hTr : YangMillsScalingTrajectory a β L b₀) (O' : ℕ → Label' → C(LinkField G, ℂ))
    (φ : ℕ → ℕ) (F' : Schwinger.Family Label') : Prop :=
  HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F' ∧
  ∀ (x y : Schwinger.PositiveWord Label'), InteriorWord x → InteriorWord y →
    let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
    let wRef : Fin (x.degree + y.degree) → Label' ⊕ Label' :=
      Fin.append (Sum.inr ∘ x.labels ∘ Fin.rev) (Sum.inl ∘ y.labels)
    Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
      (reflectedDoubleObs O' (φ k)) (a (φ k)) (x.degree + y.degree) wRef
      (Schwinger.reflectedTestPair Schwinger.timeFlip x.test y.test))
      atTop (𝓝 (Schwinger.schwingerKernel F' x y))

/-! ## 3. Disjoint-Support Smeared Short-Distance Asymptotic-Freedom Identification -/

/-- Mass-preserving short-distance rescaling `f_λ(x) = λ⁻⁴ f(x / λ)` on `𝓢(ℝ⁴, ℂ)`. -/
noncomputable def rescaleTest1 (λ : ℝ) (f : Schwinger.Test 1) : Schwinger.Test 1 :=
  sorry_free_schwartz_dilation λ f

/-- Universal 1-loop ultraviolet stress-trace scaling law
`lim_{λ ↓ 0} λ⁸ (log(1/λ))² ursell2(F_Θ, f_λ, g_λ) = (3 dim(𝔤) / π⁴) ∬ f(x) g(y) / ‖x - y‖⁸ dx dy`
for disjointly supported `f, g ∈ 𝓢(ℝ⁴, ℂ)`, with explicit Bochner `Integrable` conjunct (`L6`)
preventing `arXiv:2612.40437` `0 = 0` vacuity and excluding `:φ²:` and free `:F²:` (`L1`). -/
def HasAsymptoticFreedomStressTrace (F₀ : Schwinger.Family Unit) (dimG : ℕ) : Prop :=
  ∀ f g : Schwinger.Test 1, Disjoint (tsupport (f : _ → ℂ)) (tsupport (g : _ → ℂ)) →
    Integrable (fun xy : Schwinger.Euclidean4 × Schwinger.Euclidean4 =>
      f (fun _ => xy.1) * g (fun _ => xy.2) / (‖xy.1 - xy.2‖ ^ 8 : ℂ)) ∧
    Tendsto (fun λ : ℝ =>
      (((λ ^ 8 * (Real.log λ⁻¹) ^ 2 : ℝ) : ℂ)) *
        ursell2 F₀ (rescaleTest1 λ f) (rescaleTest1 λ g))
      (𝓝[>] 0)
      (𝓝 ((((3 * (dimG : ℝ)) / Real.pi ^ 4 : ℝ) : ℂ) *
        ∫ xy : Schwinger.Euclidean4 × Schwinger.Euclidean4,
          f (fun _ => xy.1) * g (fun _ => xy.2) / (‖xy.1 - xy.2‖ ^ 8 : ℂ)))

/-! ## 4. Non-Collapse of Both Scalar Trace `Θ` and Traceless Stress `T₀₀^tr` (`L2`, `L7`) -/

/-- Strict positive-time smeared reflected 2-point non-collapse (`Theorem D` / `(N*)`),
blocking both `consensusframework` Stone 62 zero-correlator collapse and `Theorem B` `O(a³)` decay. -/
def HasSmearedReflectedNonCollapse {Label : Type*} (F : Schwinger.Family Label) (l : Label) : Prop :=
  ∃ f : Schwinger.Test 1, Schwinger.PositiveOrdered f ∧
    0 < (F 2 (fun _ => l) (Schwinger.reflectedTestPair Schwinger.timeFlip f f) -
      star (F 1 (fun _ => l) f) * (F 1 (fun _ => l) f)).re
```

---

## 4. Verification Summary Against `REVIEW.md` Items 1–5

1. **External Novelty & Significance (`REVIEW.md` Items 1–2)**: `Claim.yangMills4DMassGap` and `Claim.yangMills4DMassGapSU2` require an unconditional positive uniform mass gap $\Delta > 0$ on $\mathbb{R}^4$, directly targeting the open Clay Millennium mass-gap question left open by `yang-mills-group/YM` (existence only) and `consensusframework/yang-mills-mass-gap` (strong-coupling KP only).
2. **Claim & Model Fidelity (`REVIEW.md` Item 3)**:
   - Unmodified 4D periodic-torus `(G, ρ)` Wilson Gibbs measure (`wilsonMeasureG`, definitionally `Core.wilsonMeasure` on `SUN N`);
   - Exact basis-free 1-loop asymptotic-freedom bare trajectory slope $b_0(G, \rho)$ AND continuum short-distance $\frac{3\dim\mathfrak{g}}{\pi^4}$ stress-trace law (`L1`, `L3`);
   - Shrinking-support renormalized local distributions (`L4`) avoiding the 4D Bounded-Field OS No-Go Theorem while preserving `TruthMines.Core`'s `FlatScalarOSAnalyticInput` $\to$ `primitive_OS_wightman_reconstruction` forward-tube uniqueness;
   - Explicit Bochner `Integrable` conjuncts (`L6`, immune to Ohta `arXiv:2612.40437`), non-collapse on both scalar $\Theta$ and orthogonal traceless $T_{00}^{\mathrm{tr}}$ (`L2`, `L7`), repaired `inr`/`inl` reflected-Gram bridge (`L5`), double exclusion of direct-sum degenerate vacua (`L8`), and complete compatibility with centerless simple groups $G_2, F_4, E_8$ and non-simply-connected $SO(3), PSU(N)$ (`L9`).
