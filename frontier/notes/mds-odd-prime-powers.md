---
status: active
related: [mds-conjecture-non-prime-fields]
summary: Active campaign on the MDS conjecture over odd prime powers (GF(81), GF(121), GF(125)), with Lean exclusion of all deficient Glynn 10-arc lifts over GF(81).
---

# MDS Conjecture Over Odd Prime Powers

Checked on 2026-12-08. Over prime fields $\mathbb{F}_p$, Ball (2012) proved the MDS conjecture ($n \le q + 1$). Over odd prime powers $q = p^h$ ($h \ge 2$), the first open dimensions begin around $\mathbb{F}_{81}$ ($k \ge 5$), $\mathbb{F}_{121}$, and $\mathbb{F}_{125}$. Active work lives on `campaign/mds-odd-prime-powers`.

Machine-checked Lean 4 theorems in `TruthMines/CatalecticantCubicArcRigidity` establish Frobenius-bidegree $(1, d_1)$ first-order Hasse-jet collapse, complete vanishing on projective $m$-arcs ($m \ge 5$) in $\mathrm{PG}(3, F)$, biconditional Catalecticant cubic first-order Hasse-jet normal rational curve rigidity for $m \ge 8$ in $\mathrm{PG}(4, F)$ over every field with $(2 : F) \ne 0$ (at the minimum non-trivial arc size $r + 4 = 8$, three points below Castelnuovo's $2r + 3 = 11$ quadric-intersection threshold, uniformly across all characteristics $\ne 2$), sharp characteristic-free $\mathrm{PG}(5, F)$ dimension cap $\dim \le 4$ and exact normal rational curve nullity $\dim = 4$ for $m \ge 9$ ($6 \le \dim$ for $6 \le m \le 8$), projection-kernel descent from $\mathrm{PG}(5, F)$ to $\mathrm{PG}(4, F)$, and an explicit Veronese Cayley–Bacharach nine-arc over $\mathrm{ZMod}\; 19$ certified to have exact nullity $\dim = 4$ without lying on a normal rational curve (refuting the $m = 9$ analogue of $\dim = 4 \implies \mathrm{LiesOnProjectiveNRC}$ while leaving open the $m \ge 10$ converse `FivefoldTenArcCubicJetRigidityConverse`). Further Lean 4 theorems established on `campaign/mds-odd-prime-powers` include `FrobeniusBidegreeNrcBarrier`, `FanSystemConicRigidity`, `FanThresholdGap`, `ArcMatrixKernelRigidity`, `FanSubfieldObstruction`, and `GlynnHeightExclusion` (excluding nonzero left kernels on all lifts of the full Glynn 10-arc over $\mathbb{F}_{81}$ via exact split-row factorizations across all 71 representative pencils).

## Verified obstructions

- **First-open excess equals $1$ if and only if $p = 3$ (`FanThresholdGap`).** This rules out the one-step Fan-threshold route for $p \ge 5$ (including $\mathbb{F}_{121}$ and $\mathbb{F}_{125}$).
- **Standalone $D_3^{(2)}(9)$ rigidity is unconditionally false in characteristic $3$ (`FanSubfieldObstruction`).** Universal subfield-arc left kernels (`subfield_arc_chowdhury_kernel`) and projected Glynn 9-arcs refute standalone $D_3^{(2)}(9)$ rigidity over every field $\mathbb{F}_{3^{2m}}$ containing $\sqrt{-1}$ (including $\mathbb{F}_9$ and $\mathbb{F}_{81}$), and universal 5-set descent fails even on normal rational curves.
- **1D BBT dual collapse and low-degree NRC shortcuts fail.** Both H1-BBT (1D local dual collapse $= 0$ across all open $k$), subarc Frobenius-bidegree $W(G)$ over $\mathbb{F}_{3^h}$, degree-1 NRC kernels, Frobenius–Segre $(1, t^9) \times (1, t, t^2)$ tests, and 2-pair $P_3$ sufficiency fail on 216 $\mathbb{F}_{27}/\mathbb{F}_{81}$ non-NRC 11-arcs.
- **MDS slope barrier.** The char-$p$ projected-NRC `assignSum` left-kernel obstruction imposes a slope limit $\frac{2p-3}{4p-5} < \frac{1}{2}$ (in char $3$: $7k \ge 3q + 19$, hitting $\mathbb{F}_{81}$ at $k = 38$).

## Open hypotheses

- **Restricted rigidity of `H4StarSix` on lifts of the full normal rational 10-arc over $\mathbb{F}_9 \subset \mathbb{F}_{81}$.** Compare the mixed pencil's rank-drop locus against the reciprocal heights $h_s(t) = 1/(t - s)$ ($s \in \mathbb{F}_{81} \setminus \mathbb{F}_9$, $h_s(\infty) = 0$) to either find a non-NRC counterexample or certify restricted rigidity in Lean 4.
- **Stepanov auxiliary polynomials and multivariate Hasse hyperderivatives.** Build reusable finite-field multiplicity / Hasse-derivative / Slice-Rank infrastructure in `TruthMines/Core/` to attack $p \ge 5$ prime powers where the one-step Fan route is obstructed.
