---
status: active
related: [mds-conjecture-non-prime-fields]
summary: Active campaign on the MDS conjecture over odd prime powers (GF(81), GF(121), GF(125)), with Lean exclusion of all deficient Glynn 10-arc lifts over GF(81).
---

# MDS Conjecture Over Odd Prime Powers

Checked on 2026-12-08. Over prime fields $\mathbb{F}_p$, Ball (2012) proved the MDS conjecture ($n \le q + 1$). Over odd prime powers $q = p^h$ ($h \ge 2$), the first open dimensions begin around $\mathbb{F}_{81}$ ($k \ge 5$), $\mathbb{F}_{121}$, and $\mathbb{F}_{125}$. Active work lives on `campaign/mds-odd-prime-powers`.

Machine-checked Lean 4 theorems already established on `campaign/mds-odd-prime-powers` include `FrobeniusBidegreeNrcBarrier`, `FanSystemConicRigidity`, `FanThresholdGap`, `ArcMatrixKernelRigidity`, `FanSubfieldObstruction`, and `GlynnHeightExclusion` (excluding nonzero left kernels on all lifts of the full Glynn 10-arc over $\mathbb{F}_{81}$ via exact split-row factorizations across all 71 representative pencils).

## Verified obstructions

- **First-open excess equals $1$ if and only if $p = 3$ (`FanThresholdGap`).** This rules out the one-step Fan-threshold route for $p \ge 5$ (including $\mathbb{F}_{121}$ and $\mathbb{F}_{125}$).
- **Standalone $D_3^{(2)}(9)$ rigidity is unconditionally false in characteristic $3$ (`FanSubfieldObstruction`).** Universal subfield-arc left kernels (`subfield_arc_chowdhury_kernel`) and projected Glynn 9-arcs refute standalone $D_3^{(2)}(9)$ rigidity over every field $\mathbb{F}_{3^{2m}}$ containing $\sqrt{-1}$ (including $\mathbb{F}_9$ and $\mathbb{F}_{81}$), and universal 5-set descent fails even on normal rational curves.
- **1D BBT dual collapse and low-degree NRC shortcuts fail.** Both H1-BBT (1D local dual collapse $= 0$ across all open $k$), subarc Frobenius-bidegree $W(G)$ over $\mathbb{F}_{3^h}$, degree-1 NRC kernels, Frobenius–Segre $(1, t^9) \times (1, t, t^2)$ tests, and 2-pair $P_3$ sufficiency fail on 216 $\mathbb{F}_{27}/\mathbb{F}_{81}$ non-NRC 11-arcs.
- **Projected-NRC parameter bound.** At Fan's parameters the two numerical conditions of the projected-arc kernel theorem hold whenever $(4p-5)k \ge (2p-3)q+11p-14$. For $p=3$ and $q=81$ this begins at $k=38$. Realizing the projected monomial arc requires $q+2$ distinct affine nodes in the ambient field.

## Open hypotheses

- **Parent-level Frobenius-twisted kernel rigidity for `H4StarSix` over $\mathbb{F}_{81}$.** Restricted rigidity on the 11-point projection families over both $\mathbb{F}_9$-subfield 10-arcs (one point above Fan's unconditional 10-point rank range at $p = 3, k = 6, e = 2$, `arXiv:2610.03740v2` §4.4) is now completely settled in Lean 4 (`TruthMines/FanSubfieldObstruction`: `glynn_lift_exclusion` excludes all $1{,}387{,}584$ projective height classes over the Glynn 10-arc across $71$ $\mathrm{PGL}$-orbits, and `NrcSecant.full_normal_height_rigidity` / `NrcSecant.full_normal_h4` classify all $1{,}554{,}192$ projective height classes across $21{,}586$ admissible $\mathbb{F}_9$-lines in $44$ $\mathrm{PGL}(2, 9)$ orbits on the rational normal quartic 10-arc, isolating the $72$ reciprocal degree-five normal-rational-curve classes as the unique rank-deficient parents), while `ProjectionVacuity.lean` and `FormRelationKernel.lean` prove that base-field projection descent and untwisted Cayley–Bacharach relations vanish at the `H4*` parent level. Arbitrary 11-arcs in $\mathrm{PG}(5, 81)$ (`ElevenArcChowdhuryRigidityGF81`) and the dimension-30 MDS conjecture over $\mathbb{F}_{81}$ (`MdsConjectureGF81DimensionThirty`) remain open.
- **Stepanov auxiliary polynomials and multivariate Hasse hyperderivatives.** Build reusable finite-field multiplicity / Hasse-derivative / Slice-Rank infrastructure in `TruthMines/Core/` to attack $p \ge 5$ prime powers where the one-step Fan route is obstructed.
