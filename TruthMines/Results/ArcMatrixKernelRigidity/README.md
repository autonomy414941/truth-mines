# Arc Matrix Kernel Rigidity, H4\*(5), and Projected-NRC Obstructions

This directory formalizes the foundational projection–gluing machinery for Chowdhury's lifted arc matrix $M_v^{\uparrow e}$, the complete proof of the base case $\mathrm{H4}^*(5)$ (exact characteristic-3 equivalence with degree-4 normal rational curves plus unconditional full row rank outside characteristics $2$ and $3$), and the universal characteristic-$p$ projected-NRC left-kernel obstruction that unconditionally refutes NRC-defect stratification $D(3)$ and gives a sufficient parameter range for that obstruction below the duality midpoint $1/2$.

Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Mathematical summary

For an $m$-arc $v : \mathrm{Fin}\,m \to K^{r+2}$ in $\mathrm{PG}(r+1, K)$ and lift parameter $e \ge 1$, Chowdhury's lifted matrix $M_v^{\uparrow e}$ has rows indexed by $(r+1)$-subsets $C \subset \mathrm{Fin}\,m$ and columns indexed by disjoint pairs $(S, U)$ with $|S| = r$, $|U| = e$. A left-kernel vector $y : \mathrm{Finset}(\mathrm{Fin}\,m) \to K$ (`InChowdhuryLeftKernel v e y`) satisfies
$$\sum_{i \notin S} y(S \cup \{i\}) \prod_{u \in U} \det(v_u, v_{S \cup \{i\}}) = 0$$
for every disjoint pair $(S, U)$ with $|S| = r$ and $|U| = e$.

1. **All-Dimension NRC Gluing Lemma** (`nrc_gluing_of_two_projections` in `ArcAndNrc.lean`):
   Over any field $K$, for any $k \ge 4$ and $m \ge k + 2$, if an $m$-arc $v$ in $\mathrm{PG}(k-1, K)$ has two distinct points $x_1 \ne x_2$ whose projections $\mathrm{projectFrom}\,v\,x_1$ and $\mathrm{projectFrom}\,v\,x_2$ both lie on normal rational curves in $\mathrm{PG}(k-2, K)$, then $v$ itself lies on a normal rational curve in $\mathrm{PG}(k-1, K)$.

2. **Universal Double-Projection and Zero-Extension Theorems** (`chowdhury_double_projection_to_fan_and_chowdhury` and `chowdhury_zero_extension` in `ChowdhuryMatrix.lean`):
   - Any left-kernel vector $y$ of $M_v^{\uparrow e}$ on an $(m+2)$-arc $v$ in $\mathrm{PG}(r+3, K)$ ($m \ge r+2$) projects along any two distinct centers $x_1, x_2$ to a left-kernel vector $y_2$ of $M_{v_2}^{\uparrow e}$ on the double projection $v_2$, and whenever $(2 : K) \ne 0$ and $m = 2r + 3 + e$, $y_2$ lies in Fan's reduced kernel `InFanKernelD v₂ e` (preserving nonzero support on $(r+3)$-sets containing both centers).
   - Over any field $K$, any left-kernel vector supported on a subarc of size $\ge r + 1 + e$ extends by zero to a left-kernel vector of the full arc.

3. **Exact Characterization of $\mathrm{H4}^*(5)$** (`h4star5_rigidity_any_char_ne_two`, `h4star5_full_row_rank_char_ne_two_three`, and `h4star5_char_three_iff` in `H4StarFiveRigidity.lean`):
   - Over any field $K$ with $(2 : K) \ne 0$, every $8$-arc $v$ in $\mathrm{PG}(4, K)$ with a nonzero left-kernel vector in $M_v^{\uparrow 1}$ lies on a degree-4 normal rational curve.
   - Outside characteristics $2$ and $3$, $M_v^{\uparrow 1}$ has full row rank on every $8$-arc in $\mathrm{PG}(4, K)$.
   - Over any field $K$ of characteristic $3$, an $8$-arc $v$ in $\mathrm{PG}(4, K)$ satisfies
     $$\ker_{\mathrm{left}}(M_v^{\uparrow 1}) \ne \{0\} \iff v \text{ lies on a degree-4 NRC},$$
     witnessed explicitly by the homogeneous Pullagurla-type degree-4 kernel vector on $\mathrm{homMomentVec}\,5\,(u_i)\,(w_i)$.

4. **Universal Characteristic-$p$ Projected-NRC Kernel Obstruction and All-Characteristic Non-NRC Rigidity** (`projCurve_chowdhury_kernel_nonzero` and `projCurve_no_nrc_subarc` in `ProjectedNrcObstruction.lean`):
   Let $\mathrm{projCurve}\,k\,t(i) = (1, t_i, t_i^2, \dots, t_i^{k-2}, t_i^k) \in K^k$ be the projection of a degree-$k$ normal rational curve from an external point.
   - Over any field $K$ of prime characteristic $p$, whenever $2e + 1 \le k$ and $(k - 1) + (p - 1)(2e + 1) \le m$, every $m$-arc $v = \mathrm{projCurve}\,k\,t$ has a nonzero left-kernel vector in $M_v^{\uparrow e}$, constructed explicitly via Lagrange assignment sums `assignSum` of multiplicity $p - 1$ per basis node and zero-extended from boundary size $m_0 = (k-1) + (p-1)(2e+1)$.
   - Over **any** field $K$ (including characteristic $2$), for every $k \ge 4$, **no** $(k+3)$-arc of the form $\mathrm{projCurve}\,k\,t$ lies on a normal rational curve.

5. **Unconditional Refutation of Conjecture $D(3)$ and MDS Slope Barrier** (`disproof_of_nrc_defect_stratification_j3`, `projected_nrc_mds_slope_barrier`, `projected_nrc_slope_strictly_inside_open_band`, and `projected_nrc_mds_barrier_char3` in `ProjectedNrcObstruction.lean`):
   - In $\mathrm{PG}(6, \mathbb{F}_{3^{12}})$ ($k = 7, e = 1, m = 12 = 2k - 3 + e$, $j = 3$ steps past Fan's threshold), an explicit $12$-arc on $\mathrm{projCurve}\,7\,t$ (with $\mathbb{F}_3$-linearly independent nodes $t_i$) has a rank-deficient lifted matrix $M_v^{\uparrow 1}$, yet **zero** $10$-subarcs lie on a normal rational curve, refuting $D(3)$.
   - At $m=q+2$ and Fan's lift $e=q-2k+5$, an $m$-arc on the monomial projected curve satisfies the two numerical hypotheses of `projCurve_chowdhury_kernel_nonzero` whenever
     $$(4p - 5) k \ge (2p - 3) q + 11p - 14.$$
     For every odd prime $p \ge 3$, the barrier slope $\frac{2p-3}{4p-5}$ lies strictly between Fan's slope $\frac{p-2}{2p-3}$ and the duality midpoint $\frac{1}{2}$. In characteristic $3$, this gives $7k \ge 3q + 19$, entering the open band of $\mathbb{F}_{81}$ ($k \in [30, 41]$) at $k = 38$ ($e = 10, m_0 = 79 \le 83$). A realization of this monomial model at $m=q+2$ requires at least $q+2$ distinct affine parameters in the ambient field.

## File inventory

- [Core projective arcs](../../Core/LinearAlgebra/ArcMatrix/ProjectiveArcs.lean) and [normal rational curves](../../Core/LinearAlgebra/ArcMatrix/NormalRationalCurves.lean): shared configuration predicates, coordinate projections, native projective Vandermonde determinant, standard framing, Cremona collinearity and the all-dimension two-projection gluing theorem. `ArcAndNrc.lean` retains only the six-point conic bridges.
- `ChowdhuryMatrix.lean`: `detRow`, `InChowdhuryLeftKernel`, `InFanKernelD`, projective invariance, single and double projection (`chowdhury_double_projection_to_fan_and_chowdhury`), and universal zero-extension (`chowdhury_zero_extension`, `chowdhury_zero_extension_orderEmb`).
- `H4StarFiveRigidity.lean`: bridge from `InFanKernelD` to `FanSystemConicRigidity`, all-char ($\ne 2$) rigidity (`h4star5_rigidity_any_char_ne_two`), unconditional full row rank outside char $2, 3$ (`h4star5_full_row_rank_char_ne_two_three`), explicit homogeneous NRC kernel witness in char $3$ (`homMomentVec5_chowdhury_kernel_nonzero`), and exact char-$3$ equivalence (`h4star5_char_three_iff`).
- `ProjectedNrcObstruction.lean`: `projCurve`, Schur–Vandermonde determinant (`det_projCurve`), `assignSum` combinatorics and greedy nonvanishing (`exists_assignSum_ne_zero`), universal char-$p$ projected-NRC kernel obstruction (`projCurve_chowdhury_kernel_nonzero`), all-char non-NRC rigidity (`projCurve_no_nrc_subarc`), refutation of $D(3)$ (`disproof_of_nrc_defect_stratification_j3`), and MDS slope barrier theorems (`projected_nrc_mds_slope_barrier`, `projected_nrc_slope_strictly_inside_open_band`, `projected_nrc_mds_barrier_char3`).
- `FormRelationKernel.lean`: degree-$e$ form relations (`IsFormRelation`) give left-kernel vectors of $M_v^{\uparrow e}$: products for even $e > 0$ (`formRelation_product_mem_chowdhuryLeftKernel`) and maximal minors of $k-1$ relations for odd $e$ (`formRelation_minor_mem_chowdhuryLeftKernel`). Arcs with $k \le m \le e(k-1)+1$ have no such relation (`formRelation_eq_zero_of_isArc`), in particular at the $H4^*$ level for $k \ge 6$ (`formRelation_eq_zero_at_h4star_level`) and one projection below it for $k \ge 7$ (`formRelation_eq_zero_at_projected_h4star_level`).
- `CoreBridge.lean`: the exact kernel comparison `inChowdhuryLeftKernel_iff_core_chowdhury`, using `detRow_eq_core_minor` from `ChowdhuryMatrix`. The size-sensitive arc equivalence `isArc_iff_core_isArc` is shared in Core.
- `Main.lean`: package root re-exporting all headline theorems.
- `Statement.lean`: Core arc vocabulary plus the application definitions (`detRow`, `InChowdhuryLeftKernel`, `matchingTransversal`, `matchingSign`, `IsMatchingIn`, `InFanKernelD`, `IsFormRelation`, `relationMinor`) and the four claims (`Claim.eightArcChowdhuryKernelRigidity`, `Claim.projectedNrcDefectStratificationThree_refuted`, `Claim.formRelationChowdhuryKernelsAndArcVanishing`, `Claim.universal_chowdhury_double_projection`).
- `Solution.lean`: public proofs matching each `Claim.*` declaration 1-to-1.

## Verification

```sh
lake build TruthMines.Results.ArcMatrixKernelRigidity.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ArcMatrixKernelRigidity/*.lean
```
