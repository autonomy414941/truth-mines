# Absolute PPT and Absolute Separability (`TruthMines.AbsolutePPTSeparability`)

Lean 4 formalization studying the open **Absolute PPT = Absolute Separability** problem
(Kus–Życzkowski 2001; Hildebrand 2007; Arunachalam–Johnston–Russo 2015;
Ahiable–Kothakonda–Winter `arXiv:2608.03390`, Aug 2026) on finite bipartite quantum state spaces
$\mathbb{C}^m \otimes \mathbb{C}^n$ ($2 \le m \le n$).

While $\mathrm{ASEP}_{m,n} \subseteq \mathrm{APPT}_{m,n}$ holds unconditionally (`Defs.lean`) and
equality $\mathrm{APPT}_{2,n} = \mathrm{ASEP}_{2,n}$ is classical (Hildebrand 2007), whether
$\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ holds remains **open for every dimension $3 \le m \le n$**
(beginning with $3 \otimes 3$, $3 \otimes 4$, and $4 \otimes 4$).

## Unconditional Formal Results

1. **Single-LMI Degree-3 Positivstellensatz Proof of Sharp Two-Qutrit Purity (`17 / 121`)**
   (`HildebrandLMI.lean`, `TwoQutritPurity.lean`, `CurvedBoundaryStates.lean`):
   From **one** $3 \times 3$ Hildebrand symmetric LMI (`hildebrandLMI_posSemidef_of_isAbsolutelyPPT`)
   and an explicit 154-monomial positive-integer degree-3 remainder (`twoQutritRemainder`), we prove
   with zero KKT face enumeration that every $\rho \in \mathrm{APPT}_{3,3}$ satisfies
   $\operatorname{Tr}(\rho^2) \le \frac{17}{121}$, with equality attained at
   $\operatorname{diag}\!\left(\frac{3}{11}, \frac{1}{11}^{[8]}\right) \in \mathrm{APPT}_{3,3}$.
2. **Universal Trace-Centered Realignment Purity Envelope & Sharp `9 / 11` Two-Qutrit Maximum**
   (`RealignmentMap.lean`, `RealignmentEnvelope.lean`):
   For every quantum state $\rho$ on $\mathbb{C}^m \otimes \mathbb{C}^n$ ($2 \le m$, $1 \le n$) with
   $\operatorname{Tr}(\rho^2) \le m / n$ and every contraction $W$ ($I - W W^\dagger \succeq 0$),
   $$\operatorname{Re}\operatorname{Tr}(\mathcal{R}(\rho) W^\dagger) \le \frac{1}{\sqrt{mn}} + \sqrt{m^2 - 1}\sqrt{\operatorname{Tr}(\rho^2) - \frac{1}{mn}}.$$
   On $3 \otimes 3$, this yields the **exact global maximum**
   $\max_{\rho \in \mathrm{APPT}_{3,3},\, I - WW^\dagger \succeq 0} \operatorname{Re}\operatorname{Tr}(\mathcal{R}(\rho)W^\dagger) = \frac{9}{11} < 1$
   (sharpening Arunachalam–Johnston–Russo's qualitative bound $\|\mathcal{R}(\rho)\|_{\mathrm{tr}} \le 1$).
3. **All-Dimension Curved Determinantal `APPT` Boundary Escaping $\operatorname{conv}(\mathcal{P}_{m,n} \cup \mathrm{BALL}_{m,n})$**
   (`OrthogonalRowBessel.lean`, `RankTwoPPTCone.lean`, `CurvedBoundaryStates.lean`, `ConvexHullEscape.lean`):
   Across **every** bipartite dimension $2 \le m \le n$ and $0 < b$, $0 \le \delta \le b$, the
   full-rank curved boundary family
   $\lambda(b,\delta) = \frac{1}{(mn-1)b + 2\sqrt{b\delta} + \delta}(b + 2\sqrt{b\delta}, b^{[mn-2]}, \delta)$
   satisfies `IsAbsolutelyPPT` over the entire continuous global unitary group $\mathcal{U}(mn)$.
   At $(b, \delta) = (1, 1/4)$, the full-rank rational spectrum $\frac{1}{4mn+1}(8, 4^{[mn-2]}, 1)$
   is strictly separated by $L(x) = 2x_{mn-1} + x_1 - x_0$ from the **entire convex hull**
   $\operatorname{conv}(\mathcal{P}_{m,n} \cup \mathrm{BALL}_{m,n})$ of Tran's inscribed linear
   polytope (`arXiv:2611.01492`) and the Gurvits–Barnum Frobenius ball.
4. **Explicit All-Dimension Separability on Curved Singular-PT and Bell Orbits**
   (`CubeRootGadget.lean`, `SingularPTOrbitSeparability.lean`, `BellOrbitSeparability.lean`):
   Using a 3-point cube-root-of-unity ($\omega^3 = 1$) rank-1 product-projector identity, both the
   singular-partial-transpose global unitary orbit (`singularPTUnitary`) and the shared-Schmidt Bell
   orbit (`bellOrbitUnitary`) of `curvedDiagState` are proved explicitly separable (`IsSeparableState`)
   for all $2 \le m \le n$, $0 < b$, $0 \le \delta \le b$, and all local unitaries
   $(U_A, U_B) \in \mathcal{U}(m) \times \mathcal{U}(n)$.

## Module Map (All Modules `< 500` Lines)

| Module | Lines | Contents |
|---|---:|---|
| [`Defs.lean`](Defs.lean) | 327 | `IsQuantumState`, `IsSeparableCone`, `IsSeparableState`, `partialTransposeB`, `IsPPT`, `IsAbsolutelySeparable`, `IsAbsolutelyPPT`, `ASEP ⊆ APPT`, `maximallyMixedState` |
| [`SchmidtHadamard.lean`](SchmidtHadamard.lean) | 248 | `schmidtHadamard` unitary and permutation conjugation |
| [`HildebrandLMI.lean`](HildebrandLMI.lean) | 411 | General-$m \otimes n$ `hildebrandLMI` necessity on `IsAbsolutelyPPT` |
| [`TwoQutritPurity.lean`](TwoQutritPurity.lean) | 325 | Single-LMI 154-monomial Positivstellensatz proof of `Tr(ρ^2) ≤ 17 / 121` on `APPT_{3,3}` |
| [`OrthogonalRowBessel.lean`](OrthogonalRowBessel.lean) | 195 | Orthogonal-row Bessel inequality and two-eigenvalue product bound |
| [`RankTwoPPTCone.lean`](RankTwoPPTCone.lean) | 374 | Universal PPT theorem for `b I + 2√(bδ) |ψ⟩⟨ψ| - (b - δ) |φ⟩⟨φ|` |
| [`CurvedBoundaryStates.lean`](CurvedBoundaryStates.lean) | 244 | `curvedDiagState_isAbsolutelyPPT` and `exists_twoQutrit_isAbsolutelyPPT_purity_eq` |
| [`ConvexHullEscape.lean`](ConvexHullEscape.lean) | 419 | `curvedQuarter_escapes_convexHull` across all `2 ≤ m ≤ n` |
| [`CubeRootGadget.lean`](CubeRootGadget.lean) | 128 | 3-point $\omega^3 = 1$ pure product-projector average `cubeRootPair_isSeparableCone` |
| [`SingularPTOrbitSeparability.lean`](SingularPTOrbitSeparability.lean) | 321 | `curvedSingularPTOrbit_isSeparableState` for all `2 ≤ m ≤ n` and local unitaries |
| [`BellOrbitSeparability.lean`](BellOrbitSeparability.lean) | 239 | `curvedBellOrbit_isSeparableState` for all `2 ≤ m ≤ n` and local unitaries |
| [`RealignmentMap.lean`](RealignmentMap.lean) | 246 | Bipartite matrix realignment `realignMap` and contraction Frobenius/identity bounds |
| [`RealignmentEnvelope.lean`](RealignmentEnvelope.lean) | 458 | `realignMap_contraction_le_purity_envelope`, `twoQutrit_realignment_le_nine_elevenths`, and exact `9 / 11` attainment |
| [`Main.lean`](Main.lean) | 109 | Unified headline theorems |
| [`Questions.lean`](Questions.lean) | 112 | Settled frontier theorems and open `3 ⊗ 3` / all-dimension `APPT = ASEP` conjectures |

## Verification

```sh
OPENBLAS_NUM_THREADS=1 lake build TruthMines.AbsolutePPTSeparability.Main TruthMines.AbsolutePPTSeparability.Questions
```
